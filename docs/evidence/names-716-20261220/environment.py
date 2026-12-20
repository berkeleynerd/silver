"""Check retained imports, then create a fresh proof workspace for #716."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import time

from materialize import HERE, MODULES, PRIVATE, PROOF, ROOT, check, digest, generate

HOST = "linux-x86_64"
RETAINED = HERE.parent / "public-table-705-20261220/retained"


def run(lean, out, *args):
    started = time.monotonic()
    command = [lean, "-j2", "-DwarningAsError=true", *args]
    result = subprocess.run(command, cwd=out, env=dict(os.environ, LEAN_PATH=str(out),
                            LEAN_NUM_THREADS="2"), stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(*args, result.returncode, round(time.monotonic() - started, 3), flush=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def compile_module(lean, out, name):
    path = Path("Silver") / (name + ".lean")
    obj = path.with_suffix(".olean")
    check(not (out / obj).exists(), obj)
    print(name, digest(out / path), flush=True)
    run(lean, out, "-o", obj, path)


def environment(stage, out):
    check(not any(out.iterdir()), "Use an empty experiment directory")
    cpus = sorted(os.sched_getaffinity(0))
    check(len(cpus) == 2, "Reserve and bind to two CPUs")
    print("Affinity", *cpus, "Lean threads 2", flush=True)
    os.chdir(ROOT)
    for audit in (RETAINED / "audit.py", PRIVATE / "audit.py"):
        subprocess.run([sys.executable, "-B", audit], check=True)
    retained = runpy.run_path(str(RETAINED / "audit.py"))
    expected = json.loads((RETAINED / "receipt.json").read_bytes())
    live = json.loads((stage / ".silver" / HOST / "lean-evidence.json").read_bytes())
    check(live["run_id"] == expected["project"]["lean_run"], "retained Lean run")
    check(retained["summary"](live["workspace_inputs_sha256"]) == expected["project"]["workspace"],
          "retained Lean workspace")
    check(retained["summary"](live["inputs_sha256"]) == expected["project"]["lean"],
          "retained Lean inputs")
    cache = retained["cache"](stage, live)
    check(cache == expected["lean"]["cache"], "retained objects and toolchain")
    print(live["run_id"], cache["historical_objects"], cache["additional_files_now"], flush=True)
    lean = (stage / ".tools" / HOST / "lean/bin/lean").resolve(strict=True)
    check(digest(lean) == "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
          "retained Lean executable")
    version = (PROOF / "lean-toolchain").read_text().strip().split(":v")[1]
    check(run(lean, out, "--version").startswith(f"Lean (version {version},"), version)
    base = stage / retained["PROOF"] / retained["LIB"] / "Silver"
    for src in base.rglob("*"):
        if src.name.endswith((".olean", ".olean.private", ".olean.server", ".ir")):
            if src.name.startswith("AxiomAudit."):
                continue
            target = out / "Silver" / src.relative_to(base)
            target.parent.mkdir(exist_ok=True, parents=True)
            target.symlink_to(src)
    for name in MODULES:
        check(not (out / "Silver" / f"{name}.olean").exists(), name)
    generate(out)
    return lean


def prepare(stage, out):
    lean = environment(stage, out)
    for name in MODULES:
        compile_module(lean, out, name)
    return lean
