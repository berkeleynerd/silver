"""Freeze the four successful Linux #702 runs. Use the original workspaces."""
from hashlib import sha256
import json
import lzma
from pathlib import Path
import sys


def fingerprint(path):
    return sha256(path.read_bytes()).hexdigest()


def journal(lab, registry, group):
    log = (lab / (group + ".log")).read_text()
    rid = log.split()[2]
    events = [json.loads(s) for s in (registry / rid / "events.jsonl").read_text().splitlines()]
    assert all(e["run_id"] == rid for e in events)
    start, end = events[0], events[-1]
    lean = group.startswith("lean-lab/")
    cpus = [0, 1, 2] if lean else [4, 5, 6, 7]
    assert start["event"] == "started" and start["task"] == "#702"
    assert start["host"] == "linux-x86_64" and start["cpu_affinity"] == cpus
    assert start["workers"] == len(cpus)
    assert end["event"] == "finished" and end["outcome"] == "success"
    begin, finish = [e["monotonic_ns"] for e in events if e.get("phase") == "native-tool"]
    prep, = [e["inputs"] for e in events if e["event"] == "prepared"]
    command, = [e["command"] for e in events if e["event"] == "command"]
    host = start["worktree"]["resolved"]

    def clean(path):
        if path.endswith("/lean/bin/lean"):
            return "$LEAN"
        return path.replace(host, "$HOST").replace(str(lab), "$LAB")

    inputs = {}
    for p, recorded in prep["inputs_sha256"].items():
        assert fingerprint(Path(p)) == recorded, p
        assert clean(p) not in inputs
        inputs[clean(p)] = recorded
    if lean:
        assert log.split("\n", 2)[2] == (lab / "lean/receipt.txt").read_text()
        assert fingerprint(Path(command[-4])) == inputs["$LEAN"]
    return dict(run=rid, workers=len(cpus), affinity=cpus, seconds=end["duration_seconds"],
                tool_seconds=(finish-begin)/1e9, inputs=inputs, command=list(map(clean, command)),
                tools={k:v["sha256"] for k,v in prep["tools"].items()})


def pack(lab, registry, lean_run):
    groups = {"proof": "contract", "build": "build", "test": "check",
              "lean": "lean-lab/" + lean_run}
    meta = {k: journal(lab, registry, g) for k, g in groups.items()}
    for key, data in meta.items():
        print(key, data["run"], len(data["inputs"]), data["seconds"], data["tool_seconds"])
    folder = lab / "contract/obj/explore/reader/gnatprove"
    assert {p.name for p in folder.glob("*.spark")} == {"defining.spark", "spelling.spark"}
    proof = {name: (folder / name).read_text().replace(str(lab), "$LAB")
             for name in ("defining.spark", "spelling.spark", "gnatprove.sarif", "gnatprove.out")}
    proof["sessions"] = {p.parent.name: p.read_text() for p in folder.glob("*/why3session.xml")}
    observed = json.loads((lab / "check.log").read_text().split("\n", 2)[2])
    record = dict(journals=meta, proof=proof, tests=observed,
                  lean=(lab / "lean/receipt.txt").read_text())
    data = json.dumps(record, sort_keys=True).encode()
    assert b"/home/" not in data
    return lzma.compress(data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lab, registry, lean_run, output = sys.argv[1:]
    Path(output).write_bytes(pack(Path(lab), Path(registry), lean_run))
