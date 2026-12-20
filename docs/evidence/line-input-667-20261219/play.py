import json, os, select, time
from pathlib import Path
import subprocess
import sys
os.chdir(Path(sys.argv[1]).parents[2])
sys.path.insert(0, str(Path.cwd()))
from tests.test_samples import SupportedSampleTests
from tests.test_line_input import audit

case = SupportedSampleTests()
artifact = Path(sys.argv[1])
source = Path("samples/lantern_tower.adb").read_bytes()
assert (artifact / "main.adb").read_bytes() == source
print("Original bytes", len(source))
print(audit(artifact))
case.assert_application_proof_policy(artifact / "obj/gnatprove/gnatprove.sarif", selected_runtime=True)
sample = next(row for row in json.load(open("samples/manifest.json"))["samples"] if row["source"] == "lantern_tower.adb")
exe = artifact / "bin/main"
banner = sample["expected"]["stdout"].encode()
for trial in [sample] + sample["input_cases"]:
    run = subprocess.run([exe], input=trial.get("stdin","").encode(), capture_output=True, timeout=5)
    assert (run.stdout, run.stderr, run.returncode) == (trial["expected"]["stdout"].encode(), b"", trial["expected"]["exit_status"]), run
print("All manifest cases passed.")
with subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0) as child:
    def receive(expected):
        until = time.monotonic()+5
        result = b''
        while len(result) < len(expected) and select.select([child.stdout], [], [], max(0, until-time.monotonic()))[0]:
            got = os.read(child.stdout.fileno(), len(expected)-len(result))
            assert got, 'unexpected EOF'
            result += got
        assert result==expected, (result,expected)
        print(result.decode(),end='')
    try:
        receive(banner)
        for text,reply in [
          ('look', 'Hall. A brass key lies by the north door.'),
          ('go north', 'The north door is locked.'), ('unlock', 'You need a key.'), ('inventory','Empty.'),
          ('take key','Taken.'), ('take key','No key here.'), ('x'*65,'Too long. Try up to 64 characters.'),
          ('unlock\r','Use printable ASCII.'), ('inventory','Brass key.'), ('go north','The north door is locked.'),
          ('unlock','The lock clicks open.'), ('go north','Tower. You light the beacon. The fleet is safe!'),
          ('look','Tower. The harbor shines below. Stairs lead south.'), ('go south','Back in the Hall.'),
          ('look','Hall. The tower lies north.'), ('unlock','Already open.'), ('inventory','Brass key.')]:
            print('>',ascii(text))
            child.stdin.write(text.encode()+b'\n')
            receive(reply.encode()+b'\n')
        print('> EOF')
        assert child.communicate(timeout=5)==(b'',b'') and child.returncode == 0
    finally:
        if child.poll() is None: child.kill()
run = subprocess.run([exe],input=b"inventory\n"*24+b"take key\n",capture_output=True,timeout=5)
assert (run.stdout,run.stderr,run.returncode) == (banner+b'Empty.\n'*24+b'Night falls. Your 24 turns are up.\n',b'',0)
print('Turn exhaustion passed.')
r,w = os.pipe()
try:
    os.set_blocking(r,False)
    os.write(w,b'take key\nexcess')
    run = subprocess.run([exe],stdin=r,capture_output=True,timeout=5)
    assert (run.stdout,run.stderr,run.returncode) == (banner+b'Taken.\nRead error.\n',b'',1)
    print('Reported read error after prefix, exit 1.')
finally:
    os.close(r); os.close(w)
