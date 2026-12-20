"""Exercise the actual driver on a fresh original for each case."""
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent / "main-capacity-689-20261220"))
from family import source
from measure import trial

# Successes use the original tool routing. Only fault cases use inject.py.
CASES = {
    "candidate": [("later",4265),("overshoot",4266),("unsafe",4265),("bad-end",4265),("edge",4096)],
    "control": [("later",4265),("edge",4096)],
    "fault": [(name,4265) for name in ("tool-error","missing","proof-change","build-change")],
}


def original(label,size):
    data = source(1,size)
    if label=="unsafe":
        data = data.replace(b"X + 1",b"X + 2")
    elif label=="bad-end":
        data = data.replace(b"end Update;",b"end Updata;")
    return data


def run(folder, installation, trace, label, size):
    folder.mkdir()
    variant = installation.name
    root = installation/".silver/linux-x86_64"
    exe = root/"compiler/bin/silver"
    data = original(label, size)
    main = folder/"main.adb"
    main.write_bytes(data)
    if variant=="fault":
        os.environ.update(TRIAL_ROOT=str(root),TRIAL_FAULT=label)
    before = set(root.glob("program-*"))
    cmd = [str(trace),"-E","LD_LIBRARY_PATH","-ff","-y","-s","2048","-o","calls","-e",
           "trace=execve,chdir,openat,open,unlink,rename,fstat,newfstatat,statx","--",
           str(exe),"compile","main.adb"]
    stats = trial(folder,"compile",cmd)
    log = (folder/"compile.log").read_text()
    after = set(root.glob("program-*")) - before
    stats["created"] = sorted(d.name for d in after)
    ok = label=="edge" or (variant=="candidate" and label=="later")
    want = 0 if ok else 3 if variant=="fault" else 2
    if ok and stats["exit"]==0:
        built = Path(re.search(r"^Executable: (.+)$",log,re.M)[1])
        assert after == {built.parent.parent} and built.name=="main"
        assert (built.parent.parent/"main.adb").read_bytes() == data
        stats["execute"] = trial(folder,"execute",[str(built)])
    (folder/"stats.json").write_text(json.dumps(stats,indent=2)+"\n")
    print(variant,label,stats["exit"],stats["seconds"],stats["peak_tree_kib"],log[-450:],flush=True)
    assert main.read_bytes()==data and stats["guard"] is None and stats["exit"]==want
    if ok:
        assert not (folder/"execute.log").read_bytes()
        assert stats["execute"]["exit"]==0 and stats["execute"]["guard"] is None
    else:
        assert "Executable:" not in log and "Proof:" not in log and "Source:" not in log
        assert len(after)==int(variant=="fault")


if __name__ == "__main__":
    if not __debug__ or len(os.sched_getaffinity(0))>4:
        raise RuntimeError("Check affinity and assertions")
    out, installation, trace = map(Path,sys.argv[1:4])
    for label,size in CASES[installation.name]:
        run(out/label, installation, trace, label, size)
