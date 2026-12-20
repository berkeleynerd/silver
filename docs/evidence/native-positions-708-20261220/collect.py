"""Rebuild the compact experiment archive on the original host."""
from hashlib import sha256
import json
import lzma
from pathlib import Path
import sys


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def journal(lab, registry, logfile, *, task="#708", failure=False):
    rid = logfile.read_text().split()[2]
    events = [json.loads(line) for line in (registry / rid / "events.jsonl").read_text().splitlines()]
    start, end = events[0], events[-1]
    assert all(e["run_id"] == rid for e in events)
    assert start["event"] == "started" and start["task"] == task and start["host"] == "linux-x86_64"
    assert end["event"] == "finished" and end["outcome"] == ("failure" if failure else "success")
    prep, = [e["inputs"] for e in events if e["event"] == "prepared"]
    cmd, = [e["command"] for e in events if e["event"] == "command"]
    times = [e["monotonic_ns"] for e in events if e.get("phase") == "native-tool"]
    assert len(times) == (1 if failure else 2)
    host = start["worktree"]["resolved"]

    def clean(s):
        return s.replace(str(lab), "$LAB").replace(host, "$HOST")

    inputs = {}
    for path, expected in prep["inputs_sha256"].items():
        assert digest(Path(path)) == expected, path
        assert clean(path) not in inputs
        inputs[clean(path)] = expected
    return dict(run=rid, outcome=end["outcome"], seconds=end["duration_seconds"],
                tool_seconds=None if failure else (times[1]-times[0])/1e9, affinity=start["cpu_affinity"], workers=start["workers"],
                command=[clean(s) for s in cmd], inputs=inputs,
                tools={k:v["sha256"] for k,v in prep["tools"].items()})


def reports(lab, folder):
    names = ["gnatprove.out", "gnatprove.sarif", *[f.name for f in folder.glob("*.spark")]]
    data = {name:(folder / name).read_text().replace(str(lab), "$LAB") for name in names}
    data["sessions"] = {f.parent.name:f.read_text() for f in folder.glob("*/why3session.xml")}
    return data


def pack(lab, registry):
    groups = ("variant-lab/build2", "variant-lab/control", "proof1", "refined", "caller",
              "initial-bin", "refined-bin", "test")
    runs = {g:journal(lab, registry, lab / (g + ".log"), failure=(g == "proof1")) for g in groups}
    proof = {g:reports(lab, lab / g / "obj/explore/positions/gnatprove")
             for g in ("proof1", "refined", "caller")}
    results = json.loads((lab / "test/results.json").read_text())
    log = (lab / "test.log").read_text()
    for k in ("initial", "refined"):
        assert results[k] in log
    data = json.dumps(dict(runs=runs, proof=proof, results=results), sort_keys=True).encode()
    assert b"/home/" not in data
    return lzma.compress(data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lab, registry, target = map(Path, sys.argv[1:])
    target.write_bytes(pack(lab, registry))
