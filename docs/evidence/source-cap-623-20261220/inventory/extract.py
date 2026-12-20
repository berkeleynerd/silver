"""Compile the inventory reader, then read an existing Linux Lean build."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

root, work = map(Path, sys.argv[1:3])
previous = Path(sys.argv[3]) if len(sys.argv) == 4 else None
# Only complete earlier rows count. Re-extract a small overlap to check order.
if previous:
    with previous.open("rb") as f:
        complete = sum(ln.endswith(b"\n") for ln in f)
    offset = max(0, complete - 1024)
else:
    offset = 0
os.environ["INVENTORY_SKIP"] = str(offset)
tools = root / ".tools/linux-x86_64/lean"
source = Path(__file__).resolve().with_name("Dependencies.lean")
os.environ.update(LEAN_PATH=str(root / ".silver/linux-x86_64/proof/.lake/build/lib/lean"),
                  LEAN_SYSROOT=str(tools), INVENTORY_TSV=str(work / "edges.tsv"),
                  LEAN_NUM_THREADS="1", PATH=str(tools / "bin") + ":" + os.environ["PATH"])
os.chdir(work)
resource.setrlimit(resource.RLIMIT_FSIZE, (2**30, 2**30))
start = time.monotonic()
for args in [["lean", "-j1", "-c", "reader.c", "-R", str(source.parent), str(source)],
             ["leanc", "-O2", "-o", "reader", "reader.c"], ["./reader"]]:
    child = subprocess.Popen(args)
    while child.poll() is None:
        try:
            rss = int((Path("/proc") / str(child.pid) / "statm").read_text().split()[1])
            if rss * os.sysconf("SC_PAGE_SIZE") > 9_000_000_000 or time.monotonic()-start > 1600:
                child.kill()
                sys.exit("Resource guard stop")
        except FileNotFoundError:
            pass
        time.sleep(.2)
    if child.returncode:
        sys.exit(child.returncode)
if previous:
    new = work / "edges.tsv"
    with previous.open("rb") as old, new.open("rb") as additional, (work/"joined.tsv").open("wb") as out:
        for i in range(complete):
            line = next(old)
            if i >= offset and line != next(additional):
                raise ValueError("Traversal order mismatch")
            out.write(line)
        for line in additional:
            out.write(line)
    print("Complete rows before continuation", complete, "overlap", complete - offset)
print("seconds", time.monotonic() - start, "KiB", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
