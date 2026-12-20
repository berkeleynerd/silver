"""Trace one real solver invocation in scratch. Pass the input and flags unchanged."""
import json
import os
from pathlib import Path
import sys
import time

name = Path(sys.argv[0]).name
binary = Path(os.environ["NATIVE_SOLVERS"]) / name
directory = Path(os.environ["CAPTURE"])
uid = f"{time.monotonic_ns()}-{os.getpid()}"
args = sys.argv[1:]
paths = [Path(arg) for arg in args if arg.endswith(".smt2")]
if len(paths) == 1:
    (directory / (uid + ".smt2")).write_bytes(paths[0].read_bytes())
merged = os.path.samestat(os.fstat(1), os.fstat(2))
with (directory / (uid + ".out")).open("w+b") as out, (directory / (uid + ".err")).open("w+b") as err:
    start = time.monotonic_ns()
    pid = os.fork()
    if pid == 0:
        os.dup2(out.fileno(), 1)
        os.dup2((out if merged else err).fileno(), 2)
        os.execv(binary, [name, *args])
    _, status, usage = os.wait4(pid, 0)
    elapsed = time.monotonic_ns() - start
    for original, target in ((out, sys.stdout.buffer), (err, sys.stderr.buffer)):
        original.seek(0)
        target.write(original.read())
        target.flush()
code = os.waitstatus_to_exitcode(status)
data = dict(solver=name, argv=args, exit=code, ns=elapsed, merged=merged,
            cpu_s=round(usage.ru_utime+usage.ru_stime, 6), maxrss_kib=usage.ru_maxrss)
(directory / (uid + ".json")).write_text(json.dumps(data) + "\n")
if code < 0:
    os.kill(os.getpid(), -code)
sys.exit(code)
