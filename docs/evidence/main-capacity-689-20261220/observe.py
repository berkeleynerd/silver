"""Capture temporary files in a private directory for one Silver compilation.

A sample can miss files. Compare names and lengths with the independent trace.
"""
from pathlib import Path
import os
import sys
import threading
from measure import CASES, run
from family import source


def observe(temp, saved, stop):
    while not stop.is_set():
        for pattern in ("GPR.*/GNAT-TEMP-*.TMP", "why_*_main-T-*.smt2"):
            for path in temp.glob(pattern):
                try:
                    dest = saved / path.relative_to(temp)
                    dest.parent.mkdir(exist_ok=True)
                    if path.is_file() and (not dest.exists() or path.stat().st_size > dest.stat().st_size):
                        data = path.read_bytes()
                        if data and len(data) < 1024 * 1024:
                            dest.write_bytes(data)
                except FileNotFoundError:
                    continue
        stop.wait(.001)


if __name__ == "__main__":
    if not __debug__ or len(os.sched_getaffinity(0)) > 4:
        raise RuntimeError("Use assertions and the managed CPU share")
    root, silver, trace = map(Path, sys.argv[1:4])
    temp, saved = root/"tmp", root/"sample"
    if len(sys.argv) > 4:
        length = int(sys.argv[4])
        while length - len(bytes(temp)) > 180:
            temp /= "d" * 149
        temp /= "p" * (length - len(bytes(temp)) - 1)
        assert len(bytes(temp)) == length
    temp.mkdir(mode=0o700, parents=True)
    saved.mkdir(mode=0o700)
    os.environ["TMPDIR"] = str(temp)
    stop = threading.Event()
    watcher = threading.Thread(target=observe, args=(temp, saved, stop))
    watcher.start()
    try:
        CASES["three"] = source(3, 4096)
        run(root, "three", silver, trace)
    finally:
        stop.set()
        watcher.join()
    for f in sorted(saved.rglob("*")):
        if f.is_file():
            print(f.relative_to(saved), f.stat().st_size)
