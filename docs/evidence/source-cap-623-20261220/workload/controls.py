"""Follow-up checks after the 256-branch observation guard.

The reduced tasks only test the independent endpoint argument. They never
substitute for the original program or any GNATprove job.
"""
from pathlib import Path
import os
import resource
import shutil
import subprocess
import sys

from cases import emit
from inventory import inventory
from measure import digest, invoke, OPTIONS, run, write
from overlay import overlay


def probe(root, driver, silver):
    root.mkdir()
    emit(root, "base", 0)
    body = root / "p.adb"
    body.write_text(body.read_text().replace("      if X < 9 then\n", "").replace("      end if;\n", ""))
    sites = inventory(root, guarded=False)
    (root / "capture").mkdir()
    os.environ["CAPTURE"] = str(root / "capture")
    silver_result = subprocess.run([silver, "check", root / "main.adb"], cwd=root, capture_output=True,
                                   text=True, timeout=15)
    observed = invoke(root, [driver, *OPTIONS], root.name)
    write(root / "negative.json", dict(observed, sites=sites, silver_check=silver_result.returncode,
          stdout=silver_result.stdout, stderr=silver_result.stderr))
    assert silver_result.returncode and observed["exit"] and not observed["stop"]


def project(out, solver, guarded, side):
    root = out / (("guarded" if guarded else "unprotected") + "-" + side)
    root.mkdir()
    (root / "capture").mkdir()
    os.environ["CAPTURE"] = str(root / "capture")
    goal = "(<= 0 (+ x 1))" if side == "lower" else "(<= (+ x 1) 9)"
    script = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (and (<= 0 x) (<= x 9)))\n"
    if guarded:
        script += "(assert (< x 9))\n"
    script += f"(assert (not {goal}))\n(check-sat)\n"
    path = root / "goal.smt2"
    path.write_text(script)
    result = invoke(root, [solver, "--rlimit=3515000", "--prenex-quant=none", "--stats-internal", path], root.name)
    write(root / "projection.json", result)
    expected = "sat" if not guarded and side == "upper" else "unsat"
    assert result["exit"] == 0 and (root / "log").read_text().splitlines()[0] == expected


def main(out, silver):
    assert not any(out.iterdir())
    assert 1 <= len(os.sched_getaffinity(0)) <= 3
    assert resource.getrlimit(resource.RLIMIT_STACK)[0] == 65536 * 1024
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_FSIZE, (512 * 1024**2, 512 * 1024**2))
    driver = overlay(out / "overlay")
    original = Path(shutil.which("gnatprove")).resolve()
    write(out / "versions.json", dict(output=subprocess.check_output([original, "--version"], text=True),
          driver_sha256=digest(original), silver_sha256=digest(silver),
          scripts={p.name: digest(p) for p in sorted(Path(__file__).parent.glob("*.py"))}))
    solver = out / "overlay/libexec/spark/bin/cvc5"
    for guard in (True, False):
        for side in ("lower", "upper"):
            project(out, solver, guard, side)
    probe(out / "negative", driver, silver)
    for kind, n, mode in [("state", 32, "direct"), ("state", 16, "whole"),
                          ("fan", 64, "whole"), ("block", 64, "whole"),
                          ("expr", 64, "whole"), ("unused", 64, "whole")]:
        row = run(out, driver, silver, kind, n, mode)
        if row["exit"] or row["stop"]:
            raise RuntimeError(row)


if __name__ == "__main__":
    main(*[Path(arg).resolve() for arg in sys.argv[1:]])
