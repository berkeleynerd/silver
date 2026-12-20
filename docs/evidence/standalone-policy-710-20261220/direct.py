"""Recreate the indexed SPARK comparison with both names after the old cursor."""
from pathlib import Path
import shutil
import sys

work, repo = map(Path, sys.argv[1:])
sys.path.insert(0, str(repo / "docs/evidence/project-discovery-693-20261220"))
import trials

if not __debug__:
    raise RuntimeError("Enable assertions")
trials.OPTIONS[trials.OPTIONS.index("--memlimit=1000")] = "--memlimit=4000"
print([trials.tool_id(shutil.which(k)) for k in ("gnatprove", "gprbuild")])
trials.direct(work, 4265, True)
