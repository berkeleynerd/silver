"""Replay #623 in a fresh directory. Use via the managed command in README.md."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from tempfile import TemporaryDirectory

TARGETS = ["ApplicationUnits", "SourceDeclarations", "GuardedExamples"]
OPTIONS = ["-j2", "-M8192", "-DwarningAsError=true", "-DmaxErrors=1"]
EXPECTED = {
    "baseline": set(),
    "01-cut": {"Admission"},
    "02-admitted": {"Cursor", "Semantics"},
    "03-entries": {"ApplicationUnits", "GuardedSemantics"},
    "04-pack": {"ApplicationUnits", "GuardedSemantics"},
    "05-payload": {"ApplicationUnits", "GuardedSemantics"},
    "06-default": {"ApplicationUnits", "GuardedSemantics"},
    "07-capacity": {"ApplicationUnits", "GuardedObligations"},
    "08-ranges": {"ApplicationUnits", "GuardedObligations"},
    "09-discharge": set(),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def closure(src, *, witness=False):
    modules = {}

    def visit(name):
        if name in modules:
            return
        code = (src / "Silver" / f"{name}.lean").read_bytes().decode("utf-8")
        deps = re.findall(r"^(?:public )?import Silver\.(\w+)$", code, re.M)
        for dep in deps:
            visit(dep)
        modules[name] = (code, deps)
    for target in TARGETS:
        visit(target)
    if witness:
        visit("FiniteWitness")
    return modules


def execute(lean, work, name, source):
    path = Path("Silver") / f"{name}.lean"
    dest = work / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(source)
    cmd = [lean, *OPTIONS, "-o", str(path.with_suffix(".olean")), str(path)]
    start = time.monotonic()
    with (work / f"{name}.log").open("w+") as out:
        proc = subprocess.Popen(cmd, cwd=work, env={**os.environ, "LEAN_PATH": str(work)},
                                stdout=out, stderr=subprocess.STDOUT, text=True)
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                break
            mem = Path(f"/proc/{proc.pid}/status").read_text()
            rss = re.search(r"VmRSS:\s+(\d+)", mem)
            if rss and int(rss.group(1)) >= 9_000_000:
                proc.kill()
            time.sleep(0.05)
        out.seek(0)
        output = out.read()
    proc.returncode = os.waitstatus_to_exitcode(status)
    return {"exit": proc.returncode, "seconds": round(time.monotonic() - start, 3),
            "peak_kib": usage.ru_maxrss, "output": output}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("tree", type=Path)
    p.add_argument("lean", type=Path)
    p.add_argument("work", type=Path)
    args = p.parse_args()
    work, lean = args.work.resolve(), args.lean.resolve()
    work.mkdir(parents=True, exist_ok=False)
    here = Path(__file__).parent.resolve()
    pins = json.loads((here / "pins.json").read_text())
    modules = closure(args.tree / "proof")
    hashes = {name: digest(data.encode()) for name, (data, _) in modules.items()}
    if hashes != pins["files"]:
        raise RuntimeError("Input closure differs from " + pins["source"])
    info = {"lean": subprocess.check_output([lean, "--version"], text=True).strip(),
            "binary_sha256": digest(lean.read_bytes()), "options": OPTIONS,
            "cpu_affinity": sorted(os.sched_getaffinity(0)), "rss_stop_kib": 9_000_000,
            "modules": {}}
    if not 0 < len(info["cpu_affinity"]) <= 2:
        raise RuntimeError("Expected affinity restricted to at most two CPUs")
    if info["lean"] != pins["lean"] or info["binary_sha256"] != pins["binary"]:
        raise RuntimeError("Lean version or executable differs from the pinned Linux tool")
    info["source"] = pins["source"]
    info["scripts"] = {path.name: digest(path.read_bytes()) for path in sorted(here.iterdir())
                       if path.suffix in {".patch", ".py", ".lean"} or path.name == "pins.json"}
    inputs = work / "inputs"
    (inputs / "Silver").mkdir(parents=True)
    for name, (code, deps) in modules.items():
        (inputs / "Silver" / f"{name}.lean").write_text(code)
        info["modules"][name] = {"sha256": digest(code.encode()), "deps": deps}
    info["runs"] = {}
    cache = {}
    for patch in [None, *sorted(here.glob("*.patch"))]:
        stage = patch.stem if patch else "baseline"
        if patch:
            subprocess.run(["git", "apply", "-p0", "--no-index", patch.resolve()], cwd=inputs, check=True)
        results = info["runs"][stage] = {}
        stage_dir = work / stage
        (stage_dir / "Silver").mkdir(parents=True)
        witness = stage == "09-discharge"
        if witness:
            (inputs / "Silver" / "FiniteWitness.lean").write_bytes(
                (here / "FiniteWitness.lean").read_bytes())
        for name, (code, deps) in closure(inputs, witness=witness).items():
            fingerprint = digest(code.encode())
            result = results[name] = {"sha256": fingerprint}
            blocked = [dep for dep in deps if results[dep].get("exit") != 0]
            if blocked:
                result["blocked"] = blocked
                continue
            key = digest((fingerprint + "".join(results[d]["key"] for d in deps)).encode())
            result["key"] = key
            if key in cache:
                result.update(reused=cache[key], exit=0)
                for obj in (work / cache[key] / "Silver").glob(name + ".*"):
                    if obj.suffix != ".lean":
                        (stage_dir / "Silver" / obj.name).hardlink_to(obj)
            else:
                record = execute(lean, stage_dir, name, code)
                result.update(record)
                print(stage, name, record["exit"], record["seconds"], flush=True)
                if record["exit"] == 0:
                    cache[key] = stage
                elif record["exit"] != 1 or ".lean:" not in record["output"] or stage == "baseline":
                    raise RuntimeError(record["output"])
                else:
                    print(record["output"][:600], flush=True)
                    for obj in (stage_dir / "Silver").glob(name + ".*"):
                        if obj.suffix != ".lean":
                            obj.unlink()
            (work / "report.json").write_text(json.dumps(info, indent=2) + "\n")
        (work / "report.json").write_text(json.dumps(info, indent=2) + "\n")

    if list(info["runs"]) != list(EXPECTED):
        raise RuntimeError("Missing or extra stage")
    if any(r.get("exit") != 0 for r in results.values()):
        raise RuntimeError("Unresolved final modules. Inspect report.json.")
    audit_source = (here / "Audit.lean").read_text()
    info["audit"] = execute(lean, stage_dir, "Audit", audit_source)
    (work / "report.json").write_text(json.dumps(info, indent=2) + "\n")
    if info["audit"]["exit"]:
        raise RuntimeError(info["audit"]["output"])
    from inventory import ledger
    with TemporaryDirectory(dir=work) as scratch:
        ledger(args.tree, work, Path(scratch))
    for stage, modules in info["runs"].items():
        failed = {name for name, item in modules.items() if item.get("exit")}
        if failed != EXPECTED[stage]:
            raise RuntimeError(f"Unexpected failure set for {stage}: {failed}")
    print((work / "counts.json").read_text())


if __name__ == "__main__":
    main()
