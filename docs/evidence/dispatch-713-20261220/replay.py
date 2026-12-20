"""Recheck the isolated #713 proof and audit the fresh Lean environment."""

from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROOF = Path(sys.argv[3]).resolve(strict=True)
LEAN = Path(sys.argv[1]).resolve(strict=True)
OUT = Path(sys.argv[2]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
if any(OUT.iterdir()):
    raise SystemExit("Use an empty output directory")
(OUT / "Silver").mkdir()
env = dict(os.environ, LEAN_PATH=str(OUT), LEAN_NUM_THREADS="2")


def run(*args):
    proc = subprocess.run([LEAN, "-j2", "-DwarningAsError=true", *args],
                          cwd=OUT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


def fingerprint(path):
    print(sha256(path.read_bytes()).hexdigest(), path.name, flush=True)


version = (PROOF / "lean-toolchain").read_text().strip().split(":v")[1]
if not run("--version").startswith(f"Lean (version {version},"):
    raise SystemExit("Lean version differs from proof/lean-toolchain")
for path in [LEAN, PROOF / "lean-toolchain", Path(__file__), HERE / "check.sh"]:
    fingerprint(path)
cache = Path(sys.argv[6]).resolve(strict=True) / "Silver"
for directory, _, files in os.walk(cache):
    folder = Path(directory)
    dest = OUT / "Silver" / folder.relative_to(cache)
    dest.mkdir(exist_ok=True)
    for name in files:
        if name.endswith((".olean", ".olean.server", ".olean.private")) and not name.startswith("AxiomAudit."):
            (dest / name).symlink_to(folder / name)
sources = [Path(sys.argv[4]), Path(sys.argv[5])] + [
    Path(sys.argv[7]) / (name + ".lean") for name in
    ("Gaps", "LayoutLexical", "PublicTable", "NameSlots", "Entry", "Installation",
     "Small", "Dispatch", "Walk", "Bridge")
] + [
    HERE / (name + ".lean") for name in
    ("FirstDispatch", "HeaderCursor", "Lexemes713", "IntegerLeaves713", "ValueObject713",
     "FormalUse713", "Guard713", "Increment713", "Assignment713", "Rank713", "Control713",
     "Procedure713", "Walk713", "Bridge713")
]
if set(HERE.glob("*.lean")) != {p for p in sources if p.parent == HERE}:
    raise SystemExit("Unlisted or missing #713 source")
modules = {}
for path in sources + [PROOF / "Silver" / "AxiomAudit.lean"]:
    fingerprint(path)
    target = Path("Silver") / path.name
    if (OUT / target.with_suffix(".olean")).exists():
        raise SystemExit(f"module collision: {path.name}")
    shutil.copyfile(path, OUT / target)
    run("-o", target.with_suffix(".olean"), target)
    modules[path.stem] = len(re.findall(r"^theorem ", path.read_text(), re.M))
commands = ["import Silver.AxiomAudit"] + ["import Silver." + p.stem for p in sources]
for name in ["selectedRemaining", "admittedTable", "publicTransport"]:
    commands += ["#check Silver.Dispatch713." + name, "#print axioms Silver.Dispatch713." + name]
commands += ["#silver_audit"]
(OUT / "Audit.lean").write_text("\n".join(commands) + "\n")
audit = run("Audit.lean")
if not all(f"SILVER_MODULE Silver.{mod}\n" in audit for mod in modules) or "Silver axiom audit passed" not in audit:
    raise SystemExit("Missing module in audit")
print("Named theorems by module", modules)
print("Audited Silver modules", len(re.findall(r"^SILVER_MODULE ", audit, re.M)))
