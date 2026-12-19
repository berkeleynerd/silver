"""Measure a fresh script or isolated probe under dev.py tool on Linux."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MIB = 2**20
OPTIONS = ("--subdirs=explore -U --mode=all --report=all --warnings=continue "
           "--checks-as-errors=on --level=2 --prover=cvc5,z3,altergo --steps=100000 "
           "--timeout=0 --memlimit=4000 -j1 --no-loop-unrolling --no-inlining").split()


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def live_source(script, package):
    prefix, rest = script.split("         -- Script\n")
    _, dispatch = rest.split("         -- Dispatch\n")
    context = "with Console;\n" if package == "Console" else ""
    return (context + prefix + f"         {package}.Read_Line (Line, N, Status);\n"
            + "         -- Dispatch\n" + dispatch)


def available():
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) // 1024
    raise RuntimeError("MemAvailable missing")


def sample(pid):
    stack, seen = [pid], set()
    total = why = 0
    proving = False
    while stack:
        pid = stack.pop()
        if pid in seen:
            continue
        seen.add(pid)
        proc = Path("/proc") / str(pid)
        try:
            for task in (proc / "task").iterdir():
                stack.extend(map(int, (task / "children").read_text().split()))
            name = (proc / "comm").read_text().strip()
            rss = int((proc / "statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
        except (OSError, IndexError):
            continue
        total += rss
        proving |= name == "gnatprove"
        if name == "gnatwhy3":
            why = max(why, rss)
    return total, why, proving


def measure(cmd, log):
    def disk():
        return min(shutil.disk_usage(p).free for p in (log.parent, "/tmp")) // MIB

    free = minimum = available()
    space = disk()
    if free < 24576 or space < 4096 or len(os.sched_getaffinity(0)) != 1:
        raise RuntimeError("Check headroom and pin one CPU")
    peak = why = samples = 0
    first = last = None
    with log.open("x") as stream:
        start = time.monotonic()
        job = subprocess.Popen(cmd, stdout=stream, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            while job.poll() is None:
                total, high, proving = sample(job.pid)
                peak, why = max(peak, total), max(why, high)
                samples += 1
                now = time.monotonic()
                if proving:
                    first, last = first or now, now
                minimum = min(minimum, available())
                if now - start > 240 or peak > 12288*MIB or minimum < 12288 or disk() < 3072:
                    raise RuntimeError("resource stop")
                time.sleep(.025)
        finally:
            if job.poll() is None:
                os.killpg(job.pid, signal.SIGKILL)
                job.wait()
    if job.returncode:
        raise RuntimeError(log.read_text()[-2000:])
    return dict(elapsed_s=round(time.monotonic()-start, 3), tree_bytes=peak,
                gnatwhy3_bytes=why, samples=samples, available_mib=free,
                min_available_mib=minimum, disk_mib=space,
                gnatprove_span_s=round(last-first, 3) if first else None)


def run(root, out, name, mode):
    tools = root / ".silver/linux-x86_64"
    silver = tools / "compiler/bin/silver"
    prover = tools / "image-tools/bin/gnatprove"
    folder = out / f"{name}-{mode}"
    folder.mkdir()
    script = (HERE / f"{name}.adb").read_text(encoding="ascii")
    source = folder / "main.adb"
    print(folder.name, flush=True)
    if mode == "script":
        source.write_text(script)
        log = folder / "compile.log"
        elapsed = measure([silver, "compile", source], log)
        target, = re.findall(r"^Source: (.+)$", log.read_text(), re.M)
        work = Path(target).parent
        if work.parent != tools or not re.fullmatch(r"program-[a-zA-Z0-9]{6}", work.name):
            raise ValueError("unexpected compiler workspace")
        reports = work / "obj/gnatprove"
        for line in (f"Proof: {reports}/main~1.spark", f"Executable: {work}/bin/main"):
            if line not in log.read_text().splitlines():
                raise ValueError(line)
        if (work / "main.adb").read_bytes() != script.encode() or source.read_bytes() != script.encode():
            raise ValueError("source mismatch")
    elif mode == "live":
        work = folder
        source.write_text(live_source(script, "Console"))
        for item in ("console.adb", "console.ads", "probe.gpr"):
            shutil.copyfile(HERE / item, work / item)
        for item in ("silver_io.ads", "silver_io.adb", "silver_output_libc.ads"):
            shutil.copyfile(root / "src" / item, work / item)
        project = work / "probe.gpr"
        elapsed = measure([prover, "-P", project, *OPTIONS], folder / "proof.log")
        reports = work / "obj/explore/gnatprove"
        with (folder / "build.log").open("x") as log:
            subprocess.run(["gprbuild", "-P", project, "-p", "-j1", "-cargs:Ada", "-gnatdM"],
                           stdout=log, stderr=subprocess.STDOUT, timeout=60, check=True)
    else:
        raise ValueError(mode)
    files = [*work.glob("*.ad?"), *work.glob("*.gpr"), *reports.glob("*.spark"),
             reports / "gnatprove.sarif", reports / "gnatprove.out", work / "bin/main"]
    hashes = {p.name: digest(p) for p in sorted(files)}
    (folder / "paths.txt").write_text(f"{work}\n{reports}\n")
    data = dict(measurement=elapsed, sha256=hashes, silver=digest(silver), gnatprove=digest(prover))
    (folder / "capture.json").write_text(json.dumps(data, indent=2)+"\n")
    print(elapsed, flush=True)


if __name__ == "__main__":
    for case in sys.argv[3:]:
        run(Path(sys.argv[1]), Path(sys.argv[2]), *case.split("-"))
