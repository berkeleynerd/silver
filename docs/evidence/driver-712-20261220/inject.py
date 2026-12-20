"""Negative controls only. Alter one private artifact after a successful tool return."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
tool, flag, project, *args = sys.argv[1:]
stage = Path(tool).name
case = Path(project).parent
assert stage in ("gnatprove","gprbuild") and flag == "-P"
assert case.name.startswith("program-") and case.parent == Path(os.environ["TRIAL_ROOT"])
assert case.resolve() == case and case.parent.parents[1].name == "fault"
fault = os.environ["TRIAL_FAULT"]
assert fault in ("proof-change","build-change","missing","tool-error")
if fault == "tool-error":
    assert stage == "gnatprove"
    print("injected tool failure", flush=True)
    sys.exit(17)
status = subprocess.call(sys.argv[1:])
if status:
    sys.exit(status)
if stage == ("gprbuild" if fault=="build-change" else "gnatprove"):
    if fault == "missing":
        artifact = case/"obj/gnatprove/main~1.spark"
        before = artifact.read_bytes()
        assert b"VC_RANGE_CHECK" in before
        artifact.rename(case/"withheld")
    else:
        artifact = case/"main.adb"
        before = artifact.read_bytes()
        assert len(before)==4265 and before[4097:4103]==b"Update"
        artifact.write_bytes(before[:4097]+b"u"+before[4098:])
    print("injected", fault, stage, hashlib.sha256(before).hexdigest(), flush=True)
