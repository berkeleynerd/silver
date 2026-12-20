"""Freeze declared managed inputs, observations and selected report contents."""
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import runpy
import sys

from exercise_driver import CASES, HERE
import collect
import replay

TOOLS = runpy.run_path(str(HERE.parent/"native-positions-708-20261220/collect.py"))
MODES = ("local","candidate","control","fault",*("test-"+k for k in CASES))
SCOPE = ("snapshot","driver","recheck","command")


def journal(lab, registry, key):
    failed = key in ("local","driver","recheck")
    logfile = lab/(key+".log")
    rid = logfile.read_text().split()[2]
    trace = [replay.parse(s) for s in (registry/rid/"events.jsonl").read_text().splitlines()]
    assert all(e["run_id"] == rid for e in trace)
    first, end = trace[0], trace[-1]
    assert first["event"]=="started" and first["task"]=="#712" and first["host"]=="linux-x86_64"
    assert end["event"]=="finished" and end["outcome"]==("failure" if failed else "success")
    prep, = [e["inputs"] for e in trace if e["event"]=="prepared"]
    cmd, = [e["command"] for e in trace if e["event"]=="command"]
    marks = [e["monotonic_ns"] for e in trace if e.get("phase")=="native-tool"]
    assert len(marks)==(1 if failed else 2)
    host = first["worktree"]["resolved"]
    def clean(text):
        return text.replace(str(lab),"$LAB").replace(host,"$HOST").replace(
            str(lab.parent/"main-capacity-689/trace-tool"),"$TRACE")
    inputs = {}
    for path, value in prep["inputs_sha256"].items():
        data = Path(path).read_bytes()
        if key=="local" and Path(path)==HERE/"prepare.py":
            data = (lab/"failed-prepare.py").read_bytes()
        assert sha256(data).hexdigest()==value, path
        assert clean(path) not in inputs
        inputs[clean(path)] = value
    return dict(run=rid, outcome=end["outcome"], seconds=end["duration_seconds"],
                tools={k:v["sha256"] for k,v in prep["tools"].items()},inputs=inputs,
                affinity=first["cpu_affinity"], workers=first["workers"],
                command=[clean(s) for s in cmd], tool_seconds=None if failed else (marks[1]-marks[0])/1e9,
                diagnostics=[clean(line) for line in logfile.read_text().splitlines()
                             if "silver.adb:" in line and "error:" in line])


def events(folder, exe, project):
    # Retain successful driver opens in the private workspace, in order.
    # SIGCHLD marks the shell returns. No environment strings are retained.
    own, = [f for f in folder.glob("calls.*") if f.read_text().startswith('execve("'+str(exe)+'",')]
    seq = []
    for line in own.read_text().splitlines():
        if line.startswith("--- SIGCHLD"):
            seq.append("child "+re.search(r"si_status=(\d+)",line)[1])
        match = re.match(r'^open(?:at)?\(.*(O_RDONLY|O_WRONLY).* = \d+<([^>]+)>$',line)
        if match:
            path = Path(match[2])
            action = "read " if match[1]=="O_RDONLY" else "write "
            if path == folder/"main.adb":
                seq.append(action+"original")
            elif project and path.is_relative_to(project):
                seq.append(action+str(path.relative_to(project)))
    return seq


def samples(lab):
    for variant, cases in CASES.items():
        host = lab/variant
        root = host/".silver/linux-x86_64"
        exe = root/"compiler/bin/silver"
        for label, _ in cases:
            folder = lab/("test-"+variant)/label
            row = collect.capture(folder, host)
            names = row["stats"]["created"]
            project = root/names[0] if names else None
            row["opens"] = events(folder,exe,project)
            row["driver"] = TOOLS["digest"](exe)
            stats = replay.parse((folder/"stats.json").read_text())
            assert stats["argv"][-3:] == [str(exe),"compile","main.adb"]
            if project:
                row["snapshot"] = (project/"main.adb").read_text()
                row["product"] = (project/"bin/main").is_file()
                if row["stats"]["exit"]:
                    row["log"] = row["log"].replace(str(project),"$CASE")
                    row["withheld"] = TOOLS["digest"](project/"withheld") if (project/"withheld").exists() else None
                    row["reports"] = sorted(p.name for p in (project/"obj/gnatprove").glob("*.spark"))
                else:
                    assert stats["execute"]["guard"] is None
                    assert stats["execute"]["argv"] == [str(project/"bin/main")]
                    row["sessions"] = {f.parent.name:f.read_text() for f in
                                       (project/"obj/gnatprove").glob("*/why3session.xml")}
            print(variant,label,row["stats"]["exit"],len(row["opens"]),row["stats"]["seconds"])
            yield variant+"/"+label,row


def pack(lab, registry, host):
    stages = {k:journal(lab,registry,k) for k in (*MODES,*SCOPE)}
    proof = {k:TOOLS["reports"](lab,lab/"candidate/.silver/linux-x86_64/compiler/obj/explore"/k/"gnatprove")
             for k in SCOPE}
    for k,r in stages.items():
        print(k,r["run"],len(r["inputs"]),round(r["seconds"],2),r["tool_seconds"])
    # Check every generated proof input on disk. The line selector changes
    # solver attempts, but the compiler produced the same thirteen inputs.
    base = lab/"candidate/.silver/linux-x86_64/compiler/obj/explore"
    generated = {}
    for key in ("recheck","command"):
        generated[key] = {f.stem:[f.stat().st_size,TOOLS["digest"](f)] for f in
                          (base/key/"gnatprove").glob("*.gnat-json")}
        assert generated[key].keys()==proof[key]["sessions"].keys()
    assert generated["recheck"]==generated["command"]
    for name in generated["command"]:
        assert ((base/"recheck/gnatprove"/(name+".gnat-json")).read_bytes() ==
                (base/"command/gnatprove"/(name+".gnat-json")).read_bytes())
    results = dict(stages=stages, proof=proof, generated=generated, trials=dict(samples(lab)),
                   pilot=(lab/"failed-prepare.py").read_text())
    text = json.dumps(results,sort_keys=True).replace(str(host),"$HOST").replace(str(lab),"$LAB")
    assert "/home/" not in text
    return lzma.compress(text.encode())


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lab,registry,host,output = map(Path,sys.argv[1:])
    output.write_bytes(pack(lab,registry,host))
