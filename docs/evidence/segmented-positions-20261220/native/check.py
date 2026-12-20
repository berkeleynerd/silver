"""Audit the fresh experimental reports, then build and run those sources."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "positions": {"Positions", "Positions.Advance", "Positions.Depth",
                  "Positions.Reset", "Positions.Ordinal", "Positions.Index"},
    "windows": {"Windows", "Windows.Feed", "Windows.Take", "Windows.After",
                "Windows.Refill"},
    "exercise": {"Exercise", "Exercise.Compare", "Exercise.Check_Stop"},
}


def inputs(root):
    files = [root / "probe.gpr", *sorted((root / "src").glob("*"))]
    return {str(p.relative_to(root)): p.read_bytes() for p in files}


def inspect(path):
    d = json.loads(path.read_bytes())
    assert d["progress"] == "PROGRESS_PROOF" and d["stop_reason"] == "STOP_REASON_NONE"
    assert not (d["pragma_assume"] or d["skip_proof"] or d["skip_flow_proof"])
    entities = {d["entities"][key]["name"]: status for key, status in d["spark"].items()}
    for name in EXPECTED[path.stem]:
        assert entities[name] == "all", (name, entities)
    for name, status in entities.items():
        if status != "all":
            assert (status == "spec" and name.startswith("Positions.Freegp")
                    and name.endswith(".Free")), (name, status)
    result = {}
    for group, kinds in [("flow", {"flow"}), ("proof", {"prover", "trivial"})]:
        checks = d[group]
        assert checks
        for check in checks:
            assert check["severity"] == "info" and check["how_proved"] in kinds, check
        result[group] = Counter(check["rule"] for check in checks)
    result["diagnostics"] = sorted({c["message"]["text"] for c in d["warn_error"]})
    return result


def main(root):
    original = inputs(HERE)
    assert inputs(root) == original
    reports = root / "obj/explore/positions/gnatprove"
    units = {p.stem: inspect(p) for p in reports.glob("*.spark")}
    assert units.keys() == EXPECTED.keys()
    subprocess.run(["gprbuild", "-P", "probe.gpr", "-p", "-j2"], cwd=root, check=True)
    assert inputs(root) == original
    run = subprocess.run([root / "obj/exercise"], cwd=root, capture_output=True,
                         timeout=10, check=True)
    assert not (run.stdout or run.stderr)
    assert inputs(root) == original
    result = {"sha256": {k: hashlib.sha256(v).hexdigest() for k, v in original.items()},
              "reports": units, "exercise": {"exit": run.returncode, "output_bytes": 0}}
    (root / "obj/result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    main(Path(sys.argv[1]).resolve())
