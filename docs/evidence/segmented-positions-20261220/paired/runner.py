"""Paired Linux frontends. Run under scripts/dev.py tool, using fresh scratch."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
from inputs import SMALL, LARGE, PROJECT, validate, chunks, files

MIB = 1024**2
PROOF = """gnatprove -P probe.gpr -U --mode=all --report=all --warnings=continue
--checks-as-errors=on --level=2 --prover=cvc5,z3,altergo --steps=100000
--timeout=0 --memlimit=4000 -j1 --no-loop-unrolling --no-inlining
--debug-save-vcs -v""".split()
BUILD = "gprbuild -P probe.gpr -p -j1 -v".split()
SCAN = "gcc -c -gnat2022 -gnatc -gnata -gnato -gnatdl -gnatdd -gnatdx -Isrc".split()


def memory():
    return int(re.search(r"MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) // 1024


def headroom(root):
    mb = memory()
    disk = shutil.disk_usage(root).free // MIB
    if mb < 16000 or disk < 6000:
        raise RuntimeError((mb, disk))
    return dict(available_mib=mb, disk_free_mib=disk)


def peak(pid):
    todo, seen, total = [pid], set(), 0
    while todo:
        k = todo.pop()
        if k in seen:
            continue
        seen.add(k)
        p = Path("/proc") / str(k)
        try:
            for task in (p/"task").iterdir():
                todo.extend(map(int, (task/"children").read_text().split()))
            total += int((p/"statm").read_text().split()[1])
        except (OSError, IndexError):
            pass
    return total * os.sysconf("SC_PAGE_SIZE") // 1024


def limits():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (12*1024*MIB, 12*1024*MIB))


def trial(root, label, argv):
    row = dict(headroom(root), argv=argv)
    t = time.monotonic()
    sampled = 0
    guard = None
    with (root/(label+".log")).open("xb") as log:
        p = subprocess.Popen(argv, cwd=root, stdout=log, stderr=subprocess.STDOUT,
                             start_new_session=True, preexec_fn=limits)
        try:
            while p.poll() is None:
                sampled = max(sampled, peak(p.pid))
                if sampled > 8*1024**2 or time.monotonic()-t > 120 or memory() < 12288 or \
                        shutil.disk_usage(root).free < 4096*MIB or log.tell() > 16*MIB:
                    guard = "resource stop"
                    break
                time.sleep(.02)
        finally:
            if p.poll() is None:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
    return dict(row, exit=p.returncode, guard=guard, peak_tree_kib=sampled,
                seconds=round(time.monotonic()-t, 3))


def compare(root, case):
    names = {"main.adb"} if case in LARGE else set(files(case))
    assert {x.name for x in (root/"src").iterdir()} == names
    assert (root/"probe.gpr").read_bytes() == PROJECT
    data = {}
    for name in sorted(names):
        digest = sha256()
        with (root/"src"/name).open("rb") as f:
            for b in chunks(case, name):
                assert f.read(len(b)) == b
                digest.update(b)
            assert not f.read(1)
            data[name] = dict(bytes=f.tell(), sha256=digest.hexdigest())
    return data


def tool_id(path):
    path = Path(path).resolve()
    with path.open("rb") as f:
        digest = sha256()
        while b := f.read(MIB):
            digest.update(b)
    return dict(name=path.name, bytes=path.stat().st_size, sha256=digest.hexdigest())


def run(root, case):
    row = dict(headroom(root.parent), case=case)
    (root/"src").mkdir(parents=True)
    (root/"probe.gpr").write_bytes(PROJECT)
    for name in (["main.adb"] if case in LARGE else files(case)):
        with (root/"src"/name).open("xb") as f:
            for part in chunks(case, name):
                f.write(part)
    row["inputs"] = compare(root, case)

    def stage(label, argv):
        r = trial(root, label, argv)
        row[label] = r
        assert row["inputs"] == compare(root, case)
        (root/"run.json").write_text(json.dumps(row, indent=2)+"\n")
        print(case, label, r["exit"], r["seconds"], r["peak_tree_kib"], flush=True)
        if r["guard"]:
            raise RuntimeError(r)
        return r["exit"] == 0

    # Separate semantic-only diagnostic frontend. No linking after failed proof.
    target = "main.adb" if len(row["inputs"]) == 1 else "p.adb"
    stage("scan", SCAN + ["src/"+target])
    if stage("prove", PROOF) and stage("build", BUILD):
        stage("execute", ["./obj/main"])


if __name__ == "__main__":
    if not __debug__ or not 1 <= len(os.sched_getaffinity(0)) <= 2:
        raise RuntimeError("Enable assertions and use one or two assigned CPUs")
    validate()
    dest = Path(sys.argv[1]).resolve()
    dest.mkdir(parents=True)
    gcc = shutil.which("gcc")
    compiler = subprocess.check_output([gcc, "-print-prog-name=gnat1"], text=True).strip()
    prove = Path(shutil.which("gnatprove")).resolve()
    tools = [gcc, compiler, prove, prove.parents[1]/"libexec/spark/bin/gnat2why", shutil.which("gprbuild")]
    (dest/"tools.json").write_text(json.dumps(list(map(tool_id, tools)), indent=2)+"\n")
    for case in sys.argv[2:]:
        assert case in SMALL + LARGE
        run(dest/case, case)
