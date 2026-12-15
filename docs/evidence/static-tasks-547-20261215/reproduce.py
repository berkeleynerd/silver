#!/usr/bin/env python3
"""Reproduce the three #547 producer probes in a fresh directory on Linux."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from check import CHECKOUT, PACKET, SUPPORT, sha256
from review import fixtures

PROOF = [
    "--subdirs=explore/application", "-U", "--mode=all", "--report=all",
    "--warnings=continue", "--checks-as-errors=on", "--level=2",
    "--prover=cvc5,z3,altergo", "--steps=100000", "--timeout=0", "--memlimit=1000",
    "--no-loop-unrolling", "--no-inlining", "-v",
]
BUILD = ["--subdirs=native", "-p", "-v", "-cargs:Ada", "-gnatdM", "-gargs"]


def reproduce(installed, output, jobs, reason):
    affinity = sorted(os.sched_getaffinity(0))
    if len(affinity) > 8 or jobs not in range(1, len(affinity) + 1):
        raise SystemExit("Set CPU affinity and workers within the host allocation")
    dev = ["python3", "scripts/dev.py"]
    image_tools = subprocess.check_output(
        [*dev, "paths", "--field", "image_tools"], cwd=installed, text=True,
    ).strip()
    gnatprove = str(Path(image_tools) / "bin/gnatprove")
    observer = CHECKOUT / "docs/evidence/ravenscar-feasibility-421-20261122/observe.py"
    record = json.loads((PACKET / "records.json").read_text())
    assert sha256(observer) == record["observer"]["sha256"]
    output.mkdir()
    shutil.copytree(PACKET / "cases", output / "cases")
    runtime = output / "runtime"
    runtime.mkdir()
    for name in SUPPORT:
        source = CHECKOUT / "src" / name
        assert sha256(source) == record["silver_runtime_sha256"][name]
        shutil.copyfile(source, runtime / name)
    launcher = output / "launcher"
    launcher.mkdir()
    for name in fixtures:
        case = output / "cases" / (name + "-production-io")
        project = case / "probe.gpr"
        inputs = [project, case / "ravenscar.adc", *sorted((case / "src").glob("*.ad?")),
                  *sorted(runtime.glob("*.ad?"))]
        command = [*dev, "tool", "--task", "#547", "--jobs", str(jobs),
                   "--resource-reason", reason, "--workspace", str(case / "out")]
        for path in inputs:
            command.extend(["--input", str(path)])
        for phase, tool, options in (("proof", gnatprove, PROOF), ("build", "gprbuild", BUILD)):
            invoked = [*command, "--", tool, "-P", str(project), *options]
            run = subprocess.run(invoked, cwd=installed, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            match = re.search(r"^Managed run: (\S+)", run.stdout, re.M)
            run_id = match[1] if match else None
            filename = launcher / f"{case.name}-{phase}-{run_id}"
            filename.with_suffix(".log").write_text(run.stdout)
            filename.with_suffix(".json").write_text(json.dumps({
                "case": case.name, "phase": phase, "run_id": run_id,
                "returncode": run.returncode, "launcher_command": invoked, "cpu_affinity": affinity,
            }, indent=2) + "\n")
            run.check_returncode()
            print(f"{case.name} {phase} {run_id}", flush=True)
        subprocess.run(["taskset", "-c", str(affinity[0]), "python3", str(observer),
                        str(case / "out/bin/native/main"), str(case / "observation.json")], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("installed_checkout", type=Path)
    parser.add_argument("new_probe_root", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--resource-reason", required=True)
    args = parser.parse_args()
    reproduce(args.installed_checkout.resolve(), args.new_probe_root.resolve(),
              args.jobs, args.resource_reason)
