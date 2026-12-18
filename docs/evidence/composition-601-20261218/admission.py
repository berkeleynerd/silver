"""Use the existing Silver check command on small, complete applications."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

BASE = """package body P is
   pragma SPARK_Mode (On);
   Stored : Small := 8;
   Other : Small := 0;
   procedure Leaf is
   begin
      Other := 1;
   end Leaf;
   procedure Touch is
   begin
      Leaf;
   end Touch;
   procedure Update is
   begin
      if Stored < 9 then
         Touch;
         Stored := (Stored + 1);
      end if;
   end Update;
end P;
"""
SPEC = """package P is
   pragma SPARK_Mode (On);
   subtype Small is Integer range 0 .. 9;
   procedure Leaf;
   procedure Touch;
   procedure Update;
end P;
"""
MAIN = """with P;
procedure Main is
   pragma SPARK_Mode (On);
begin
   P.Update;
end Main;
"""


def examples():
    write = BASE.replace('Other := 1;', 'Stored := 9;')
    guarded = write.replace('Stored := (Stored + 1);',
                            'if Stored < 9 then\n            Stored := (Stored + 1);\n         end if;')
    for label, body in [('base', BASE), ('private', BASE.replace('Other := 1;', 'Other := 2;')),
                        ('transitive', write), ('guarded', guarded)]:
        yield label, {'main.adb': MAIN.encode(), 'p.ads': SPEC.encode(), 'p.adb': body.encode()}


if __name__ == '__main__':
    silver, root = map(Path, sys.argv[1:])
    rows = {'compiler_sha256': hashlib.sha256(silver.read_bytes()).hexdigest()}
    for label, inputs in examples():
        work = root / label
        work.mkdir(parents=True)
        for name, data in inputs.items():
            (work / name).write_bytes(data)
        p = subprocess.run([silver, 'check', work / 'main.adb'], capture_output=True, timeout=15)
        assert all((work / name).read_bytes() == data for name, data in inputs.items())
        rows[label] = dict(exit=p.returncode, stdout=p.stdout.decode(), stderr=p.stderr.decode(),
                           input_sha256={name: hashlib.sha256(data).hexdigest() for name, data in inputs.items()})
    print(json.dumps(rows, indent=2))
