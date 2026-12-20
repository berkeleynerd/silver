"""Linux probe for Silver's actual compile command and the descendants it launches."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from family import CASES

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"segmented-positions-20261220"/"paired"))
from runner import trial, tool_id


def run(root, name, silver, trace):
    folder = root/name
    folder.mkdir()
    original = CASES[name]
    (folder/"main.adb").write_bytes(original)
    cmd = [str(silver), "compile", "main.adb"]
    if trace:
        cmd = [str(trace), "-E", "LD_LIBRARY_PATH", "-ff", "-y", "-s", "2048", "-o", "calls", "-e",
               "trace=execve,chdir,openat,open,lseek,unlink,rename,fstat,newfstatat,statx", "--", *cmd]
    stats = trial(folder, "compile", cmd)
    assert (folder/"main.adb").read_bytes() == original
    log = (folder/"compile.log").read_text()
    print(name, len(original), stats, log[-550:], flush=True)
    assert not stats["guard"]
    if name in ("over", "unsafe"):
        assert stats["exit"] == 2 and "Executable:" not in log
    else:
        assert stats["exit"] == 0
        exe = Path(re.search(r"^Executable: (.+)$", log, re.M)[1])
        assert (exe.parent.parent/"main.adb").read_bytes() == original
        stats["execute"] = trial(folder, "execute", [str(exe)])
        assert not stats["execute"]["exit"] and not (folder/"execute.log").read_bytes()
    (folder/"stats.json").write_text(json.dumps(stats, indent=2)+"\n")


if __name__ == "__main__":
    if not __debug__ or len(os.sched_getaffinity(0)) > 4:
        raise RuntimeError("Run under the managed CPU allocation with assertions")
    root, silver, trace = map(Path, sys.argv[1:4])
    print("Silver", tool_id(silver))
    print("strace", tool_id(trace))
    for case in sys.argv[4:]:
        run(root, case, silver, trace if case in ("base", "edge", "four") else None)
