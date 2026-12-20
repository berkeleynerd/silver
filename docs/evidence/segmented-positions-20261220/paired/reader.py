"""Independent flow driver and isolated GNAT2Why reader diagnostics, no build."""
import os
import sys
import shutil
import json
from pathlib import Path
from inputs import validate
from indexed import same, FLOW
from runner import trial, tool_id

ONLY_FLOW = FLOW[:FLOW.index("-cargs:Ada")]
READ = "-c -x ada -gnatA -gnat2022 -gnata -gnato -gnatc -gnatis -gnatdl -gnatdd".split()


def diagnostic(root):
    opts, = (root/"signed/obj/gnatprove").glob("*.tmp")
    assert json.loads(opts.read_bytes())["global_gen_mode"] is True
    binary = Path(shutil.which("gnatprove")).resolve().parents[1]/"libexec/spark/bin/gnat2why"
    for case in ("null", "signed"):
        folder = root/case
        initial = same(folder, case)
        assert initial == json.loads((folder/"run.json").read_bytes())["sha256"]
        stage = folder/"diagnosis"
        stage.mkdir()
        shutil.copyfile(opts, stage/"options.json")
        row = dict(sha256=initial, binary=tool_id(binary), options=tool_id(opts))
        row["driver"] = trial(folder, "only-flow", ONLY_FLOW)
        assert same(folder, case) == initial
        row["direct"] = trial(stage, "reader", [str(binary), *READ, "-gnates=options.json",
                                                "../main.adb", "-o", "main~1.ali", "-gnateI1"])
        row["direct"]["argv"][0] = binary.name
        assert same(folder, case) == initial
        print(case, row, flush=True)
        (folder/"diagnosis.json").write_text(json.dumps(row, indent=2)+"\n")
        if case == "null":
            assert row["driver"]["exit"] == row["direct"]["exit"] == 0


if __name__ == "__main__":
    if not __debug__ or len(os.sched_getaffinity(0)) > 2:
        raise RuntimeError("Enable assertions and use the assigned CPUs")
    validate()
    diagnostic(Path(sys.argv[1]).resolve())
