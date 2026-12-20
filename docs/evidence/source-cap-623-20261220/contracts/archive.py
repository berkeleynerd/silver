"""Keep text evidence only, without checkout paths or executable files."""
import json
import lzma
from pathlib import Path
import sys

import probe


def collect(root):
    rows = {}
    for family, cases in (("probe", probe.CASES), ("frontier", ("one", "four", "consume", "sentinel"))):
        for case in cases:
            directory = root / family / case
            report = directory / "obj/explore/measure/gnatprove"
            record = rows[f"{family}/{case}"] = {"run": json.loads((directory / "run.json").read_text())}
            record["source"] = {p.name: p.read_bytes().decode() for p in (directory / "src").iterdir()}
            record["project"] = (directory / "probe.gpr").read_text()
            record["reports"] = {p.name: json.loads(p.read_bytes()) for p in report.glob("*.spark")}
            if case in ("consume", "sentinel"):
                continue
            record["orders"] = {p.name: p.read_text() for p in report.glob("*.gnat-json")}
            record["sessions"] = {p.parent.name: p.read_text() for p in report.glob("*/why3session.xml")}
            for stage, folder in (("proof", report), ("build", directory / "obj")):
                record[stage] = {p.name: p.read_text() for p in folder.glob("*.ali")
                                 if p.name in ("main.ali", "rewards.ali")}
            record["dispatches"] = []
            for p in sorted((directory / "capture").glob("*.json")):
                row = json.loads(p.read_bytes())
                task = p.with_suffix(".smt2")
                row["argv"] = [Path(s).name if s.startswith("/") else s for s in row["argv"]]
                if task.exists():
                    row["text"] = task.read_text()
                record["dispatches"].append(row)
    return rows


if __name__ == "__main__":
    data = json.dumps(collect(Path(sys.argv[1])), sort_keys=True, separators=(",", ":"))
    assert "/home/" not in data
    Path(sys.argv[2]).write_bytes(lzma.compress(data.encode()))
