"""Linux controls for fresh discovery and the first byte above Silver's policy."""
import json
import os
from pathlib import Path
import re
import shutil
import sys
import threading

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OLDER = HERE.parent / "main-capacity-689-20261220"
sys.path.insert(0, str(OLDER))
from family import CASES, source
from observe import observe
from measure import trial, tool_id
from collect import LIBS

PROJECT = HERE.parent / "indexed-main-20261018/programs/argument/program.gpr"
FRESH = {"left": 811, "peer": 811, "next": 812}
DIRECT = {"indexed": (4097, True), "default": (4097, False), "padding": (65536, False)}
OPTIONS = ("-U --mode=all --report=all --warnings=continue --checks-as-errors=on "
           "--level=2 --prover=cvc5,z3,altergo --steps=100000 --timeout=0 "
           "--memlimit=1000 -j1 --no-loop-unrolling --no-inlining").split()


def run(folder, name, command):
    outcome = trial(folder, name, command)
    (folder/(name+".json")).write_text(json.dumps(outcome, indent=2)+"\n")
    print(name, outcome["seconds"], outcome["peak_tree_kib"], outcome["exit"], flush=True)
    assert outcome["guard"] is None and outcome["exit"] == 0, (folder, name)
    return outcome


def execute(folder, exe):
    result = run(folder, "execute", [str(exe)])
    assert not (folder/"execute.log").read_bytes()
    return result


def fresh(folder, silver, trace, length):
    temp = folder/"tmp"
    while length - len(bytes(temp)) > 180:
        temp /= "d" * 149
    temp /= "p" * (length - len(bytes(temp)) - 1)
    assert len(bytes(temp)) == length
    saved, case = folder/"sample", folder/"base"
    for p in (temp, saved, case):
        p.mkdir(mode=0o700, parents=True)
    original = CASES["base"]
    (case/"main.adb").write_bytes(original)
    os.environ["TMPDIR"] = str(temp)
    cmd = [str(trace), "-E", "LD_LIBRARY_PATH", "-ff", "-y", "-s", "2048",
           "-o", "calls", "-e", "trace=%file,fstat,getdents64", "--",
           str(silver), "compile", "main.adb"]
    stop = threading.Event()
    watcher = threading.Thread(target=observe, args=(temp, saved, stop))
    watcher.start()
    try:
        stats = run(case, "compile", cmd)
    finally:
        stop.set()
        watcher.join()
    log = (case/"compile.log").read_text()
    exe = Path(re.search(r"^Executable: (.+)$", log, re.M)[1])
    assert original == (case/"main.adb").read_bytes() == (exe.parent.parent/"main.adb").read_bytes()
    stats["execute"] = execute(case, exe)
    (case/"stats.json").write_text(json.dumps(stats, indent=2)+"\n")


def inputs(size, indexed):
    project = PROJECT.read_bytes()
    if not indexed:
        project, n = re.subn(rb"   package Naming is\n.*?   end Naming;\n",
                             b"", project, flags=re.S)
        assert n == 1
    return {"main.adb": source(1, size), "program.gpr": project,
            **{name: (ROOT/"src"/name).read_bytes() for name in sorted(LIBS)}}


def direct(folder, size, indexed):
    work = folder/"project"
    work.mkdir()
    originals = inputs(size, indexed)
    for name, data in originals.items():
        (work/name).write_bytes(data)

    def verify():
        assert all((work/name).read_bytes() == data for name, data in originals.items())

    verify()
    run(folder, "prove", ["gnatprove", "-P", str(work/"program.gpr"), *OPTIONS])
    verify()
    summary = (work/"obj/gnatprove/gnatprove.out").read_text()
    assert "Unproved" in summary
    report = json.loads((work/"obj/gnatprove/main~1.spark" if indexed else
                         work/"obj/gnatprove/main.spark").read_text())
    row, = report["proof"]
    assert row["severity"] == "info" and row["rule"] == "VC_RANGE_CHECK"
    assert len(row["check_tree"]) == 2
    run(folder, "build", ["gprbuild", "-P", str(work/"program.gpr"),
                          "-p", "-j1", "-cargs:Ada", "-gnatdM"])
    verify()
    execute(folder, work/"bin/main")
    verify()


if __name__ == "__main__":
    if not __debug__ or not 1 <= len(os.sched_getaffinity(0)) <= 4:
        raise RuntimeError("Use the managed allocation and enable assertions")
    out, silver, trace = map(Path, sys.argv[1:4])
    mode = sys.argv[4]
    if mode == "direct":
        print([tool_id(shutil.which(k)) for k in ("gnatprove", "gprbuild")])
        for case, args in DIRECT.items():
            print(case, args, flush=True)
            folder = out/case
            folder.mkdir()
            direct(folder, *args)
    elif mode == "fresh":
        print(tool_id(silver), tool_id(trace))
        for case, length in FRESH.items():
            print(case, length, flush=True)
            fresh(out/case, silver, trace, length)
    else:
        raise ValueError(mode)
