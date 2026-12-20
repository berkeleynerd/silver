"""Check a same-line backend location collision using the original files."""
import json
import os
from pathlib import Path
import re
import sys
from inputs import SPEC, BODY, END, CALL, PROJECT
from runner import trial, PROOF, tool_id
from loci import DUMP


def application(wide):
    line = b"X := (X + 1); end if; if X < 9 then "
    body = BODY + line.ljust(256 if wide else len(line)) + b"X := (X + 1);" + END
    spec = SPEC.replace(b"   subtype", b" "*259+b"subtype") if wide else SPEC
    caller = CALL.replace(b"   X :", b" "*259+b"X :") if wide else CALL
    return {"p.adb": body, "p.ads": spec, "main.adb": caller}


def run(folder, wide, compiler, checkout):
    (folder/"src").mkdir(parents=True)
    src = application(wide)
    (folder/"probe.gpr").write_bytes(PROJECT)
    for name, b in src.items():
        (folder/"src"/name).write_bytes(b)
    assert sum(map(len, src.values())) <= 4096
    results = {"compiler": tool_id(compiler)}
    for label, argv in (("check", [compiler, "check", "src/main.adb"]),
                        ("silver", [compiler, "compile", "src/main.adb"]),
                        ("proof", PROOF), ("dump", DUMP)):
        item = trial(folder, label, argv)
        assert {p.name:p.read_bytes() for p in (folder/"src").iterdir()} == src
        if label in ("check", "silver"):
            item["argv"][0] = "silver"
        print(folder.name, label, item["exit"], flush=True)
        results[label] = item
        assert not item["guard"]
        if label == "silver" and item["exit"] == 0:
            message = (folder/"silver.log").read_text()
            exe = checkout/re.search(r"^Executable: (.+)$", message, re.M)[1]
            workspace = exe.parent.parent
            assert all((workspace/k).read_bytes() == v for k, v in src.items())
            report = workspace/"obj/gnatprove"
            for pattern in ("*.spark", "data_representation/*.json"):
                for f in report.glob(pattern):
                    (folder/("silver-"+f.name)).write_bytes(f.read_bytes())
            results["execute"] = trial(folder, "execute", [str(exe)])
            results["execute"]["argv"][0] = exe.name
            assert not results["execute"]["exit"] and not (folder/"execute.log").read_bytes()
        (folder/"run.json").write_text(json.dumps(results, indent=2)+"\n")
        if label == "proof" and item["exit"]:
            break


if __name__ == "__main__":
    if not __debug__ or len(os.sched_getaffinity(0)) > 2:
        raise RuntimeError("Use assertions and at most two assigned CPUs")
    for w in (False, True):
        run(Path(sys.argv[1]).resolve()/("wide" if w else "close"), w, sys.argv[2], Path.cwd())
