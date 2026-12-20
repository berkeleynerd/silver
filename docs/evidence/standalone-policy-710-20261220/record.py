"""Retain declared inputs and targeted evidence from the original Linux workspaces."""
import json
import lzma
from pathlib import Path
import runpy
import sys

from compare_policy import capture, EV, prior

tools = runpy.run_path(str(EV / "native-positions-708-20261220/collect.py"))
GROUPS = ("lookup","spelling","raw","mixed")
COUNTS = {"direct":27, "lookup":182, "spelling":174, "raw":174, "mixed":174,
          "control":182, "local":182, "test":175}


def pack(lab, registry):
    # The common prefix includes both the #708 base and the #710 laboratory.
    stages = {key:tools["journal"](lab.parent, registry, lab/(key+".log"), task="#710")
              for key in COUNTS}
    proof = {k:tools["reports"](lab.parent,lab/k/"obj/explore/names/gnatprove") for k in GROUPS}
    for k,run in stages.items():
        print(k,run["run"],len(run["inputs"]),round(run["seconds"],2),round(run["tool_seconds"],2))
    data = dict(stages=stages,proof=proof,direct=capture(lab/"direct"),
                cases=prior.parse((lab/"test/results.json").read_text()))
    payload = json.dumps(data,sort_keys=True).encode()
    assert b"/home/" not in payload
    return lzma.compress(payload)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lab, registry, out = map(Path, sys.argv[1:])
    out.write_bytes(pack(lab,registry))
