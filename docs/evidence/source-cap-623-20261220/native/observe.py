"""Time a single real solver process, forwarding argv unchanged from GNATprove."""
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
start = time.monotonic_ns()
pid = os.fork()
if pid == 0:
    os.execv(binary, [name, *args])
_, status, usage = os.wait4(pid, 0)
elapsed = time.monotonic_ns() - start
code = os.waitstatus_to_exitcode(status)
data = dict(solver=name, argv=args, exit=code, ns=elapsed,
            cpu_s=usage.ru_utime+usage.ru_stime, maxrss_kib=usage.ru_maxrss)
(directory / (uid + ".json")).write_text(json.dumps(data) + "\n")
if code < 0:
    os.kill(os.getpid(), -code)
sys.exit(code)
