"""Check post-#661 source identities against preserved managed Linux evidence."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

PIN = "23c14e91a90bd862233b40f2caa43c572b5be7b4"


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def inspect(tree, runs, extra):
    receipts = tree / "docs/evidence/line-input-667-20261219"
    result = {"base": PIN}
    native = json.loads((receipts / "native.json").read_bytes())
    implementation = native["pin"]
    result["implementation"] = implementation
    subprocess.run(["git", "diff", "--exit-code", implementation, PIN, "--",
                    "src", "proof", "scripts", "tests", "samples", "catalogue", "silver.gpr",
                    "alire.toml"], cwd=tree, check=True)
    for kind in ("native", "lean-complete"):
        info = json.loads((receipts / (kind + ".json")).read_bytes())
        run = runs / info["run"]
        for name, digest in {**info["receipts"], **info.get("reports_sha256", {})}.items():
            path = next(p / name for p in (run, run / "proof-evidence", extra)
                        if (p / name).is_file())
            assert sha(path) == digest, name
        events = list(map(json.loads, (run / "events.jsonl").read_text().splitlines()))
        assert events[-1]["event"] == "finished" and events[-1]["outcome"] == "success"
        assert all(e["run_id"] == run.name for e in events)
        if kind == "native":
            record = next(e for e in events if e["event"] == "prepared")["inputs"]
            sources = {k: v for k, v in record["inputs_sha256"].items() if not k.startswith(".")}
            assert len(sources) == info["git_bound_inputs"] == 168
            tools = {k: v["sha256"] for k, v in record["tools"].items()}
            assert tools == {k: v["sha256"] for k, v in info["tools"].items()}
            assert all(sha(Path(v["path"])) == v["sha256"] for v in record["tools"].values())
        else:
            record = events[0]["inputs"]
            sources = record["sources"]
            assert len(sources) == info["inputs"] == 3305
            tools = record["tools"]
            assert tools == info["tools"]
            assert all(sha(Path(events[0]["worktree"]["resolved"]) / k) == v for k, v in tools.items())
        for name, digest in sources.items():
            assert sha(tree / name) == digest, name
        result[kind] = dict(run=run.name, sources=len(sources), tools=tools,
                            receipts=len(info["receipts"]), reports=len(info.get("reports_sha256", {})))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(json.dumps(inspect(*(Path(x).resolve() for x in sys.argv[1:])), indent=2))
