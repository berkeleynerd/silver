"""Do two precise range checks imply two precise backend source positions?"""
import json
import os
from pathlib import Path
import sys
from inputs import SPEC, BODY, END, CALL, PROJECT
from runner import trial, PROOF, BUILD

COLUMNS = (1, 254, 255, 256, 257, 513)
DUMP = BUILD + ["-cargs:Ada", "-gnatdM", "-fdump-tree-original-lineno", "-fdump-tree-gimple-lineno"]


def source(col):
    body = BODY + b" "*(col-1) + b"X := (X + 1);\n      end if;\n      if X < 9 then\nX := (X + 1);" + END
    return {"p.adb": body, "p.ads": SPEC, "main.adb": CALL}


def run(root, col, compiler):
    (root/"src").mkdir(parents=True)
    src = source(col)
    (root/"probe.gpr").write_bytes(PROJECT)
    for name, b in src.items():
        (root/"src"/name).write_bytes(b)
    record = {"column": col}
    for label, argv in (("check", [compiler, "check", "src/main.adb"]), ("proof", PROOF),
                        ("dump", DUMP), ("run", ["./obj/main"])):
        item = trial(root, label, argv)
        if label == "check":
            item["argv"][0] = "silver"
        record[label] = item
        assert {p.name: p.read_bytes() for p in (root/"src").iterdir()} == src
        print(col, label, item["exit"], flush=True)
        if label != "check":
            assert not item["exit"] and not item["guard"]
    (root/"run.json").write_text(json.dumps(record, indent=2)+"\n")


if __name__ == "__main__":
    if not __debug__ or len(os.sched_getaffinity(0)) > 2:
        raise RuntimeError("Use assertions and at most two assigned CPUs")
    for col in COLUMNS:
        run(Path(sys.argv[1]).resolve()/str(col), col, sys.argv[2])
