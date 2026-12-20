"""One-off observation for #693. Emit only fingerprints, counts and variable presence."""
import hashlib
import json
import os
from pathlib import Path
import time

KEYS = ("PIKEOS_VERSION", "WIND_BASE", "GPR_CONFIG", "GPR_PROJECT_PATH",
        "GPR_PROJECT_PATH_FILE", "GPR_RUNTIME_PATH", "ADA_PROJECT_PATH",
        "ALR_CONFIG", "LD_LIBRARY_PATH")


def sample(folder, root):
    name = (folder/"comm").read_text().strip()
    if name not in ("gnatprove", "gprbuild", "alr", "gnatbind"):
        return None
    rows = (folder/"environ").read_bytes().split(b"\0")
    env = dict(t.split(b"=", 1) for t in rows if b"=" in t)
    temp = env.get(b"TMPDIR", b"").decode()
    if not temp.startswith(root):
        return None
    paths = env.get(b"PATH", b"")
    return dict(name=name, pid=folder.name, trial=temp[len(root):].split("/")[0],
                temp=len(temp), path=hashlib.sha256(paths).hexdigest(),
                path_bytes=len(paths), path_entries=len(paths.split(b":")),
                affinity=sorted(os.sched_getaffinity(int(folder.name))),
                present=[k for k in KEYS if k.encode() in env])


if __name__ == "__main__":
    lab = Path(os.environ["H"])
    seen = set()
    end = time.monotonic() + 115
    while time.monotonic() < end and not (lab/"direct.log").exists():
        for f in Path("/proc").glob("[0-9]*/comm"):
            if f.parent.name in seen:
                continue
            try:
                item = sample(f.parent, str(lab/"fresh") + "/")
                if item:
                    print(json.dumps(item), flush=True)
                    seen.add(f.parent.name)
            except OSError:
                continue
        time.sleep(.03)
