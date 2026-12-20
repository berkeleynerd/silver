"""Linux research harness. Run via dev.py tool in a fresh scratch workspace."""
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import shutil
import signal
import subprocess
import sys
import time

from cases import emit
from overlay import overlay, SOLVERS

MIB = 1024 * 1024
OPTIONS = ["-P", "program.gpr", "--subdirs=explore/measure", "-U", "--mode=all",
           "--report=all", "--warnings=continue", "--checks-as-errors=on", "--level=2",
           "--prover=cvc5,z3,altergo", "--steps=100000", "--timeout=0", "--memlimit=1000",
           "-j1", "--no-loop-unrolling", "--no-inlining", "--debug-save-vcs", "-v"]


def digest(p):
    with p.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def available():
    return int(next(line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
                    if line.startswith("MemAvailable:"))) // 1024


def sample(pid):
    stack, seen = [pid], set()
    rss = pss = why = 0
    while stack:
        child = stack.pop()
        if child in seen:
            continue
        seen.add(child)
        p = Path("/proc") / str(child)
        try:
            for t in (p / "task").iterdir():
                stack.extend(map(int, (t / "children").read_text().split()))
            value = int((p / "statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
            is_why = (p / "comm").read_text().strip() == "gnatwhy3"
            proportional = int(next(s.split()[1] for s in (p / "smaps_rollup").read_text().splitlines()
                                    if s.startswith("Pss:"))) * 1024
        except (OSError, StopIteration, IndexError):
            continue
        rss += value
        pss += proportional
        if is_why:
            why = max(why, value)
    return rss, pss, why


def write(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def invoke(root, command, label):
    free = available()
    disk = min(shutil.disk_usage(p).free for p in [root, "/tmp"]) // MIB
    assert free >= 24576 and disk >= 12288
    print(label, "starting", free, "MiB available", flush=True)
    samples = rss = why = pss = 0
    min_free = free
    stop = ""
    with (root / "log").open("w") as log:
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.monotonic()
        proc = subprocess.Popen(command, cwd=root, stdout=log, stderr=subprocess.STDOUT,
                                start_new_session=True)
        try:
            while proc.poll() is None:
                r, p, w = sample(proc.pid)
                rss, pss, why = max(rss, r), max(pss, p), max(why, w)
                samples += 1
                min_free = min(min_free, available())
                if rss > 8192 * MIB or min_free < 12288:
                    stop = "memory"
                if time.monotonic() - start > 70:
                    stop = "time"
                if min(shutil.disk_usage(p).free for p in [root, "/tmp"]) < 4096 * MIB:
                    stop = "disk"
                if stop:
                    break
                time.sleep(.020)
        finally:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGTERM)
                try:
                    proc.wait(5)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return dict(elapsed_s=round(time.monotonic()-start, 4), exit=proc.returncode, stop=stop,
                cpu_s=round(after.ru_utime-before.ru_utime+after.ru_stime-before.ru_stime, 6),
                available_mib=free, disk_mib=disk, min_available_mib=min_free, samples=samples,
                tree_rss_bytes=rss, tree_pss_bytes=pss, gnatwhy3_rss_bytes=why)


def plan():
    yield "base", 0, "whole"
    yield "base", 0, "direct"
    for n in (1, 8, 32):
        for kind in ("unused", "fan", "block", "expr", "branch", "state"):
            yield kind, n, "whole"
            if n == 8:
                yield kind, n, "focus"
    for kind in ("branch", "state"):
        for n in (2, 4):
            yield kind, n, "whole"
            yield kind, n, "paths"
    yield "branch", 96, "whole"
    yield "branch", 256, "whole"


def run(out, binary, silver, kind, n, mode):
    label = f"{kind}-{n}-{mode}"
    root = out / label
    root.mkdir()
    update, ranges = emit(root, kind, n)
    inputs = sorted(root.glob("*.ad?"))
    source_bytes = sum(p.stat().st_size for p in inputs)
    assert source_bytes <= 65536
    inputs.append(root / "program.gpr")
    hashes = {p.name: digest(p) for p in inputs}
    row = dict(label=label, kind=kind, n=n, mode=mode, input_sha256=hashes, source_bytes=source_bytes,
               update=update, range_lines=ranges)
    if mode == "whole" and source_bytes <= 4096:
        control = subprocess.run([silver, "check", str(root / "main.adb")], cwd=root,
                                 capture_output=True, timeout=15, text=True)
        row.update(silver_check=control.returncode, stdout=control.stdout, stderr=control.stderr)
    trace = root / "capture"
    trace.mkdir()
    os.environ["CAPTURE"] = str(trace)
    options = OPTIONS.copy()
    if mode == "focus":
        options.append(f"--limit-subp=p.adb:{update}")
    elif mode == "paths":
        options.append("--proof=per_path:all")
    elif mode == "direct":
        binary = shutil.which("gnatprove")
    assert not (root / "obj").exists()
    row.update(invoke(root, [binary, *options], label), options=options)
    assert hashes == {p.name: digest(p) for p in inputs}
    row.update(dispatch=len(list(trace.glob("*.json"))), log_sha256=digest(root / "log"))
    write(root / "run.json", row)
    print(label, row.get("silver_check"), row["exit"], row["stop"], row["dispatch"],
          row["elapsed_s"], row["tree_rss_bytes"] // MIB, flush=True)
    if row["exit"] or row["stop"]:
        print((root / "log").read_text()[-1400:], flush=True)
    return row


def main(out, silver):
    assert 1 <= len(os.sched_getaffinity(0)) <= 3
    assert resource.getrlimit(resource.RLIMIT_STACK)[0] == 65536 * 1024
    assert not any(out.iterdir())
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_FSIZE, (512 * MIB, 512 * MIB))
    binary = overlay(out / "overlay")
    support = Path(os.environ["NATIVE_SOLVERS"])
    tools = {p.name: digest(p) for p in [silver, Path(shutil.which("gnatprove")),
        Path(shutil.which("gnatls")), Path(shutil.which("gprbuild")),
        support.parents[2] / "share/spark/config/gnatprove.conf",
        *[support / f for f in (*SOLVERS, "gnat2why", "gnatwhy3", "why3server")]]}
    tools["version"] = subprocess.check_output([shutil.which("gnatprove"), "--version"], text=True)
    write(out / "tools.json", dict(host=platform.platform(), cpu=sorted(os.sched_getaffinity(0)),
          stack_bytes=resource.getrlimit(resource.RLIMIT_STACK)[0], tools=tools,
          scripts={p.name: digest(p) for p in sorted(Path(__file__).parent.glob("*.py"))}))
    errors = 0
    for kind, n, mode in plan():
        row = run(out, binary, silver, kind, n, mode)
        if row["stop"]:
            raise RuntimeError(row["stop"])
        if row["exit"] or mode != "direct" and not row["dispatch"]:
            errors += 1
            if errors >= 3:
                raise RuntimeError("Inspect the retained diagnostics")
        used = sum(p.stat().st_size for d in out.glob("*-*-*") for p in d.rglob("*") if p.is_file())
        if used > 2048 * MIB:
            raise RuntimeError("scratch storage guard")


if __name__ == "__main__":
    main(*[Path(arg).resolve() for arg in sys.argv[1:]])
