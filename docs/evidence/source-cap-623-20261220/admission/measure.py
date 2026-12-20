"""Reconstruction of the procedure-call shape reported in Silver #398."""
import hashlib
import itertools
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import time


def program(n, depth, named, alias=False):
    fields = [f"A{i}" for i in range(n)]
    inputs = ["N:in Integer", *(a + ":out Integer" for a in fields)]
    assignments = "".join(f"{a}:=N;" for a in fields)
    variables = "".join(f"X{i}:Integer:=0;" for i in range(n))
    expr = "(" * depth + ("X0" if alias else "1") + ")" * depth
    args = [expr, *(f"X{i}" for i in range(n))]
    if named:
        args = [k + "=>" + v for k, v in zip(["N", *fields], args, strict=True)]
    source = ("with Silver_IO;procedure Main is pragma SPARK_Mode(On);"
              f"procedure P({';'.join(inputs)})is begin {assignments}end P;"
              f"{variables}begin P({','.join(args)});end Main;")
    assert len(source) <= 3915
    return source.ljust(3915).encode("ascii")


def cases():
    for n, depth, named in itertools.product((1, 10, 20), (0, 700, 1400), (False, True)):
        yield f"{n}-{depth}-{'named' if named else 'pos'}", program(n, depth, named), 0
    for named in (False, True):
        yield "alias-" + ("named" if named else "pos"), program(20, 0, named, True), 2


def check(exe, directory, expected):
    start = time.monotonic_ns()
    with (directory / "log").open("w") as log:
        child = subprocess.Popen([exe, "check", directory / "main.adb"], stdout=log, stderr=subprocess.STDOUT)
        try:
            while True:
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    child.returncode = os.waitstatus_to_exitcode(status)
                    break
                if time.monotonic_ns() - start > 60_000_000_000:
                    raise RuntimeError("60 second observation guard")
                time.sleep(.0005)
        finally:
            if child.returncode is None:
                child.kill()
                child.wait()
    wall = (time.monotonic_ns() - start) * 1e-9
    assert child.returncode == expected, (directory, child.returncode, (directory/"log").read_text())
    return dict(exit=child.returncode, elapsed=round(wall, 6),
                cpu=round(usage.ru_utime+usage.ru_stime, 6), peak_kib=usage.ru_maxrss)


def measure(exe, out):
    assert len(os.sched_getaffinity(0)) == 1 and resource.getrlimit(resource.RLIMIT_STACK)[0] == 65536*1024
    out.mkdir(parents=True)
    records = {}
    for name, src, expected in cases():
        (out / name).mkdir()
        (out / name / "main.adb").write_bytes(src)
        records[name] = dict(sha256=hashlib.sha256(src).hexdigest(), runs=[])
    jobs = list(cases())
    for sequence in (jobs, list(reversed(jobs)), jobs[::2] + jobs[1::2]):
        for name, src, expected in sequence:
            row = check(exe, out / name, expected)
            assert (out / name / "main.adb").read_bytes() == src
            records[name]["runs"].append(row)
            print(name, row, flush=True)
            (out / "timings.json").write_text(json.dumps(records, indent=2) + "\n")


def audit(path):
    rows = json.loads(path.read_bytes())
    assert sorted(rows) == sorted(name for name, _, _ in cases())
    for name, src, expected in cases():
        r = rows[name]
        assert len(src) == 3915 and r["sha256"] == hashlib.sha256(src).hexdigest()
        assert [s["exit"] for s in r["runs"]] == [expected]*3
        print(name, *[statistics.median(s[f] for s in r["runs"]) for f in ("elapsed", "cpu", "peak_kib")])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    if len(sys.argv) == 1:
        audit(Path(__file__).with_name("timings.json"))
    else:
        measure(*(Path(p).resolve() for p in sys.argv[1:]))
