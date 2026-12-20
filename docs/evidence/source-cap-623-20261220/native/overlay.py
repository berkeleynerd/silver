"""Private instrumentation in scratch, patterned after scripts/bootstrap.py."""
from pathlib import Path
import os
import shutil
import sys

SOLVERS = ("cvc5", "z3", "alt-ergo")

def overlay(out):
    root = Path(shutil.which("gnatprove")).resolve().parents[1]
    support = Path("libexec/spark/bin")
    os.environ["NATIVE_SOLVERS"] = str(root / support)
    dirs = [Path(p) for p in (".", "bin", "libexec", "libexec/spark", support)]
    for d in dirs:
        (out / d).mkdir()
        for item in (root / d).iterdir():
            rel = d / item.name
            dest = out / rel
            if rel in dirs:
                continue
            if rel == Path("bin/gnatprove"):
                shutil.copy2(item, dest)
            elif d == support and item.name in SOLVERS:
                dest.write_bytes(f"#!{sys.executable} -B\n".encode() +
                                 Path(__file__).with_name("observe.py").read_bytes())
                dest.chmod(0o755)
            else:
                dest.symlink_to(item)
    return out / "bin/gnatprove"
