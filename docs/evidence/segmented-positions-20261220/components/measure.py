"""Generate a chain, focus each fresh invocation on its root or analyze it all."""
import ctypes
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import time

OBSERVER = Path(__file__).resolve().parents[2] / "source-cap-623-20261220/native"
sys.path.insert(0, str(OBSERVER))
from overlay import overlay

GPR = """project Probe is
   for Source_Dirs use ("src");
   for Object_Dir use "obj";
   for Main use ("main.adb");
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
"""
MAIN = """with Root;
procedure Main with SPARK_Mode is
begin
   if Root.Step (3) = 0 then
      null;
   end if;
end Main;
"""
OPTIONS = """-P probe.gpr --mode=all --report=all --checks-as-errors=on
--warnings=error --level=2 --prover=cvc5 --steps=100000 --timeout=60
--memlimit=4000 -j2 --no-inlining --no-loop-unrolling""".split()


def sources(length, bad):
    files = {"main.adb": MAIN}
    for i in range(length + 1):
        name = f"Layer{i}" if i else "Root"
        child = f"Layer{i + 1}"
        context = f"with {child};\n" if i < length else ""
        domain = f"{child}.Small" if i < length else "Integer range 0 .. 99"
        files[name.lower() + ".ads"] = context + f"""package {name} with SPARK_Mode is
   subtype Small is {domain};
   function Step (X : Integer) return Small;
end {name};
"""
        call = f"{child}.Step (X)" if i < length else "X"
        high = 99 if bad and i == length else 98
        files[name.lower() + ".adb"] = f"""package body {name} with SPARK_Mode is
   function Step (X : Integer) return Small is
      Y : constant Integer := {call};
   begin
      if Y in 0 .. {high} then
         return Y + 1;
      else
         return 0;
      end if;
   end Step;
end {name};
"""
    return {"probe.gpr": GPR, **{"src/" + k: v for k, v in files.items()}}


def run(root, cmd, tag):
    # Only the subprocess should be using this private directory. Watch access
    # to source files separately from the compiler's ALI dependency records.
    libc = ctypes.CDLL(None)
    fd = libc.inotify_init1(os.O_NONBLOCK | os.O_CLOEXEC)
    assert fd >= 0 and libc.inotify_add_watch(fd, os.fsencode(root / "src"), 1) >= 0
    start = time.monotonic()
    with (root / (tag + ".log")).open("wb") as log:
        p = subprocess.run(cmd, cwd=root, stdout=log, stderr=subprocess.STDOUT, timeout=90)
    seconds = round(time.monotonic() - start, 3)
    files = set()
    while True:
        try:
            events = os.read(fd, 65536)
        except BlockingIOError:
            break
        offset = 0
        while offset < len(events):
            _, mask, _, size = struct.unpack_from("iIII", events, offset)
            assert not mask & 0x4000  # IN_Q_OVERFLOW
            offset += 16
            if mask & 1 and size:
                files.add(os.fsdecode(events[offset:offset + size].rstrip(b"\0")))
            offset += size
    os.close(fd)
    result = dict(seconds=seconds, exit=p.returncode, accessed=sorted(files))
    (root / (tag + ".json")).write_text(json.dumps(result) + "\n")
    print(root.name, tag, result, flush=True)
    return p.returncode


def main(out):
    assert len(os.sched_getaffinity(0)) == 2
    out.mkdir()
    driver = overlay(out / "vendor")
    for length, bad in [(1, False), (4, False), (8, False), (8, True)]:
        root = out / ("bad" if bad else str(length))
        (root / "src").mkdir(parents=True)
        original = sources(length, bad)
        for name, text in original.items():
            (root / name).write_bytes(text.encode())
        for mode, select in [("focus", ["-u", "root.adb"]), ("whole", ["-U"])]:
            capture = root / mode
            capture.mkdir()
            os.environ["CAPTURE"] = str(capture)
            run(root, [driver, *OPTIONS, "--subdirs=explore/" + mode, *select], mode)
            assert all((root / name).read_bytes() == s.encode() for name, s in original.items())
        if not bad and json.loads((root / "whole.json").read_bytes())["exit"] == 0:
            if run(root, ["gprbuild", "-P", "probe.gpr", "-j2", "-p", "-v"], "build") == 0:
                run(root, [root / "obj/main"], "execute")
            assert all((root / name).read_bytes() == s.encode() for name, s in original.items())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(Path(sys.argv[1]).resolve())
