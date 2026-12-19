"""Collect fresh Silver results without consulting any game requirements."""
from hashlib import sha256
import json
from pathlib import Path
import platform
import re
import subprocess
import sys

from variants import sources


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def collect(silver, audit_reports, label, source, out):
    author = out / label / "main.adb"
    author.parent.mkdir()
    author.write_bytes(source)
    run = subprocess.run([silver, "compile", author], check=True, stdout=subprocess.PIPE,
                         text=True)
    root = silver.parents[2]
    paths = {}
    for field in ("Source", "Proof", "Executable"):
        value, = re.findall(f"^{field}: (.+)$", run.stdout, re.MULTILINE)
        paths[field] = Path(value)
    workspace = paths["Source"].parent
    reports = workspace / "obj/gnatprove"
    binary = workspace / "bin/main"
    if (workspace.parent != root or not re.fullmatch("program-[A-Za-z0-9]{6}", workspace.name)
            or paths != {"Source": workspace / "main.adb", "Proof": reports / "main~1.spark",
                         "Executable": binary} or paths["Source"].read_bytes() != source):
        raise ValueError(f"{label}: unexpected compiler outputs")
    print(label, workspace.name, flush=True)
    stats = audit_reports(
        reports, {"main", "silver_io", "silver_arguments", "silver_output_libc", "silver_runtime"},
        {"silver_output_libc", "silver_runtime"}, indexed_main=True, application_kind="assigned",
        application_functions=("Pickup",),
        application_formals={"Pickup": (("Owner", "in"), ("Claimant", "in"))})
    sarif = reports / "gnatprove.sarif"
    record, = json.loads(sarif.read_bytes())["runs"]
    invocation, = record["invocations"]
    prefix = f"gnatprove -P {workspace}/program.gpr "
    if not invocation["commandLine"].startswith(prefix):
        raise ValueError(f"{label}: unexpected proof project")
    policy = {"gnatprove": record["tool"]["driver"]["version"],
              "options": invocation["commandLine"][len(prefix):]}
    files = [*reports.glob("*.spark"), sarif, binary, workspace / "program.gpr",
             *workspace.glob("*.ad?")]
    hashes = {p.name: digest(p) for p in sorted(files)}
    result = subprocess.run([binary], capture_output=True, check=True, timeout=5)
    if (result.stderr or author.read_bytes() != source or paths["Source"].read_bytes() != source
            or any(digest(p) != hashes[p.name] for p in files)):
        raise ValueError(f"{label}: changed input, changed output or unexpected stderr")
    return policy, {"sha256": hashes, "audit": stats, "stdout": result.stdout.decode("ascii")}


def observe(root, silver, out):
    sys.path.insert(0, str(root))
    from scripts.check_evidence import audit_reports

    out.mkdir()
    header = {"platform": [platform.system(), platform.machine()],
              "compiler_sha256": digest(silver), "auditor_sha256": digest(root / "scripts/check_evidence.py")}
    runs = {}
    for label, source in sources():
        policy, runs[label] = collect(silver, audit_reports, label, source, out)
        if header.setdefault("policy", policy) != policy:
            raise ValueError("proof policy changed during comparison")
    # A partial run produces no complete observation file.
    (out / "observations.json").write_text(json.dumps(
        {"tools": header, "applications": runs}, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    observe(*(Path(arg).resolve() for arg in sys.argv[1:]))
