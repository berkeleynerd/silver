"""Recheck the isolated #702 model and audit the fresh Lean environment."""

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
env = dict(os.environ, LEAN_PATH=str(OUT), LEAN_NUM_THREADS="3")


def run(*args):
    proc = subprocess.run([LEAN, "-j3", "-DwarningAsError=true", *args],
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
for path in [LEAN, PROOF / "lean-toolchain", Path(__file__)]:
    fingerprint(path)
model = HERE / "Defining.lean"
for path in [Path(sys.argv[4]).resolve(strict=True), model, PROOF / "Silver" / "AxiomAudit.lean"]:
    fingerprint(path)
    target = Path("Silver") / path.name
    shutil.copyfile(path, OUT / target)
    run("-o", target.with_suffix(".olean"), target)
names = re.findall(r"^(?:@\[simp\] )?theorem (\w+)", model.read_text(), re.M)
if not names:
    raise SystemExit("No theorems selected")
commands = ["import Silver.AxiomAudit", "import Silver.Defining", "#silver_audit"]
commands.extend(f"#print axioms Silver.Defining.{name}" for name in names)
(OUT / "Audit.lean").write_text("\n".join(commands) + "\n")
audit = run("Audit.lean")
if "SILVER_MODULE Silver.Defining\n" not in audit or "Silver axiom audit passed" not in audit:
    raise SystemExit("Missing Defining audit")
print(f"Checked {len(names)} named theorems")
