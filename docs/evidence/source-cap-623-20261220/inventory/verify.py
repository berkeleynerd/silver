"""Reconcile archived #661 inputs with the tree used for #623 and its local build."""
import collections
import hashlib
import json
from pathlib import Path
import sys


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def check(path, digest):
    if sha(path) != digest:
        raise ValueError(path)


def load(path):
    return json.loads(path.read_bytes())


tree, runs, stage, native = map(Path, sys.argv[1:])
records = tree/"docs/evidence/line-input-667-20261219"
summary = {}
for kind, record, manifest in [
    ("lean", "lean-complete.json", "lean-evidence.json"),
    ("native", "native.json", "proof-inputs.json"),
]:
    prior = load(records/record)
    root = runs/prior["run"]
    cache = root if kind == "lean" else root/"proof-evidence"
    for name, digest in prior["receipts"].items():
        if name != "focused-review.json":
            check((root if (root/name).exists() else cache)/name, digest)
    current = load(cache/manifest)
    totals = collections.Counter()
    for path, digest in current["inputs_sha256"].items():
        tracked = not path.startswith(".")
        check((tree if tracked else native)/path, digest)
        totals["tracked" if tracked else "installation"] += 1
    if kind == "lean":
        if current["tools_sha256"] != prior["tools"]:
            raise ValueError("Lean tool mismatch")
        for key, base in [("tools_sha256", stage), ("workspace_inputs_sha256", stage/current["workspace"]),
                          ("artifacts_sha256", stage/current["workspace"])]:
            for path, digest in current[key].items():
                check(base/path, digest)
                totals[key] += 1
                if key == "workspace_inputs_sha256":
                    check(tree/"proof"/path, digest)
        if current["axiom_audit"] != "passed":
            raise ValueError("axiom audit")
    else:
        for name, tool in current["tools"].items():
            if prior["tools"][name]["sha256"] != tool["sha256"]:
                raise ValueError(name)
            check(Path(tool["path"]), tool["sha256"])
            totals["tools_sha256"] += 1
        for name, digest in prior["reports_sha256"].items():
            check(cache/name, digest)
            totals["reports"] += 1
            if name.endswith(".spark"):
                raw = load(cache/name)
                for field in ("flow", "proof"):
                    count = len(raw[field])
                    if count != prior["units"][Path(name).stem][field]:
                        raise ValueError((name, field, count))
                    totals[field] += count
    summary[kind] = dict(run=prior["run"], receipt=sha(records/record), compared=totals)
print(json.dumps(summary, indent=2, sort_keys=True))
