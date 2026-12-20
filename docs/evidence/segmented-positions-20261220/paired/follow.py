"""Continue a guarded diagnostic trial with the independent unmodified tools."""
import json
import os
from pathlib import Path
import sys
from runner import PROOF, trial, compare, validate


def follow(folder):
    validate()
    root = folder / "signed"
    row = json.loads((root/"run.json").read_text())
    assert row["scan"]["guard"] and "prove" not in row
    assert row["inputs"] == compare(root, "signed")
    # No debug instrumentation in either of the two fresh processes.
    # Each command has its own observation guard and neither publishes a build.
    for label, argv in (("prove", PROOF),
                        ("plain", ["gcc", "-c", "-gnatc", "-gnat2022", "-gnata", "-gnato", "src/main.adb"])):
        if label in row:
            raise ValueError(label)
        r = trial(root, label, argv)
        assert row["inputs"] == compare(root, "signed")
        row[label] = r
        (root/"follow.json").write_text(json.dumps(row, indent=2)+"\n")
        print(label, r, flush=True)


if __name__ == "__main__":
    if not __debug__ or len(os.sched_getaffinity(0)) > 2:
        raise RuntimeError("Enable assertions and use the assigned CPUs")
    follow(Path(sys.argv[1]).resolve())
