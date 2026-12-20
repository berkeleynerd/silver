"""Create the declaration ledger from replay.py outputs. Run with python3 -B."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from replay import closure, digest

HEAD = re.compile(
    r"^(?:@\[.*?\] )?(?:private |noncomputable )?"
    r"(def|abbrev|inductive|theorem|instance|structure) ([^\s:{(]+|(?=\())", re.M)
MECHANICAL = {"ApplicationUnits.Bundle.span_bounds", "ApplicationUnits.Bundle.prefix_length",
              "Cursor.isMember_correspondence", "Semantics.member_has_meaning"}


def declarations(text):
    markers = list(HEAD.finditer(text))
    decls = {}
    for i, match in enumerate(markers):
        kind, name = match.groups()
        name = name or "(anonymous digit instance)"
        stop = markers[i+1].start() if i+1 < len(markers) else len(text)
        raw = text[match.start():stop]
        code = re.sub(r"/-.*?-/", "", raw, flags=re.S).strip()
        assert name not in decls
        decls[name] = (kind, text.count("\n", 0, match.start()) + 1, code)
    return decls


def classify(label, kind, base, final):
    if not base:
        return "new"
    if not final:
        return "retired"
    if base == final:
        return "unchanged"
    if base.replace("maxSourceLength", "valueLimit") == final or label in MECHANICAL:
        return "mechanical"
    if kind != "theorem":
        return "changed definition"
    if base.partition(":=")[0] != final.partition(":=")[0]:
        return "changed statement"
    return "rewritten proof"


def ledger(tree, work, root):
    report = json.loads((work / "report.json").read_text())
    manifest = Path(__file__).parent.resolve()
    (root / "Silver").mkdir()
    for module, (code, _) in closure(tree / "proof").items():
        (root / "Silver" / f"{module}.lean").write_text(code)
    rows = {}
    counts = {}
    for stage, modules in report["runs"].items():
        if stage != "baseline":
            patch = manifest / f"{stage}.patch"
            if patch.exists():
                subprocess.run(["git", "apply", "-p0", "--no-index", patch], cwd=root, check=True)
        totals = {"theorems": Counter(), "all": Counter()}
        for module, result in modules.items():
            path = (manifest if module == "FiniteWitness" else root / "Silver") / f"{module}.lean"
            text = path.read_bytes().decode("utf-8")
            assert digest(text.encode()) == result["sha256"], path
            entries = declarations(text)
            first = None
            if result.get("exit"):
                diagnostic = re.search(r"\.lean:(\d+):\d+: error", result["output"])
                if not diagnostic:
                    raise ValueError(f"Non-proof failure: {stage} {module}")
                first = max(line for _, line, _ in entries.values() if line <= int(diagnostic[1]))
            for name, (kind, line, code) in entries.items():
                label = f"{module}.{name}"
                row = rows.setdefault(label, {"module": module, "name": name, "kind": kind})
                if stage == "baseline":
                    row.update(old_line=line, base=code)
                row.update(new_line=line, final=code)
                if "blocked" in result:
                    state = "blocked"
                elif first is None:
                    state = "pass"
                elif line == first:
                    state = "first failure"
                elif line < first:
                    state = "uncredited"
                else:
                    state = "blocked"
                row[stage] = state
                totals["all"][state] += 1
                if kind == "theorem":
                    totals["theorems"][state] += 1
        counts[stage] = totals
    totals = {"theorems": Counter(), "all": Counter()}
    columns = ["module", "name", "kind", "old_line", "new_line", "category", *report["runs"]]
    with (work / "declarations.tsv").open("w", newline="") as out:
        writer = csv.DictWriter(out, columns, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for label, row in rows.items():
            category = classify(label, row["kind"], row.pop("base", ""), row.pop("final", ""))
            row["category"] = category
            writer.writerow(row)
            totals["all"][category] += 1
            if row["kind"] == "theorem":
                totals["theorems"][category] += 1
    counts["categories"] = totals
    (work / "counts.json").write_text(json.dumps(counts, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("tree", type=Path)
    p.add_argument("work", type=Path)
    args = p.parse_args()
    with TemporaryDirectory(dir=args.work) as path:
        ledger(args.tree, args.work, Path(path))
