"""Exercise the unchanged Silver compiler and audit the accepted applications."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time


def main(checkout, out):
    sys.path.insert(0, str(checkout))
    from tests.test_library_packages import audit_package
    from scripts.check_evidence import audit_reports
    from tests.test_silver import HOST, SILVER, invoke

    out.mkdir(parents=True)
    pkg = dict(name="Counter", functions=("Read",),
               procedures={"Reset": (), "Increment": ()},
               formals={"Reset": (), "Increment": (), "Read": ()},
               states=("Value",), writes={"Reset": ("Value",), "Increment": ("Value",)},
               assigned=True)
    samples = checkout / "samples"
    result = {"compiler": hashlib.sha256(SILVER.read_bytes()).hexdigest(), "cases": {}}
    for multi in (False, True):
        original = ({p.name: p.read_bytes() for p in (samples / "package_counter").glob("*.ad?")}
                    if multi else {"main.adb": (samples / "greeting.adb").read_bytes()})
        expected = b" 9\n" if multi else b"Hello, world!\n"
        for total in (4096, 4097):
            name = ("package" if multi else "main") + "-" + str(total)
            directory = out / name
            directory.mkdir()
            inputs = original.copy()
            inputs["main.adb"] += b" " * (total - sum(map(len, original.values())))
            assert sum(map(len, inputs.values())) == total
            assert not multi or max(map(len, inputs.values())) < 4096
            for k, v in inputs.items():
                (directory / k).write_bytes(v)
            if total == 4097:
                assert (out / name.replace("4097", "4096") / "main.adb").read_bytes() + b" " == inputs["main.adb"]
            row = result["cases"][name] = dict(
                lengths={k: len(v) for k, v in inputs.items()},
                sha256={k: hashlib.sha256(v).hexdigest() for k, v in inputs.items()})
            for action in ("check", "compile"):
                before = set(HOST.artifacts.glob("program-*"))
                t = time.monotonic()
                proc = invoke(action, directory / "main.adb", timeout=240)
                (directory / (action + ".log")).write_text(proc.stdout)
                row[action] = dict(exit=proc.returncode, seconds=round(time.monotonic()-t, 3))
                assert all((directory / k).read_bytes() == v for k, v in inputs.items())
                assert proc.returncode == (0 if total == 4096 else 2), proc.stdout
                if total == 4097:
                    assert "Rejected:" in proc.stdout
                    row[action]["diagnostic"] = proc.stdout.strip()
                after = set(HOST.artifacts.glob("program-*"))
                if action == "check" or total == 4097:
                    assert before == after
                    continue
                exe = checkout / re.search(r"^Executable: (.+)$", proc.stdout, re.M)[1]
                work = exe.parent.parent
                assert after - before == {work}
                assert all((work / k).read_bytes() == v for k, v in inputs.items())
                reports = work / "obj/gnatprove"
                if multi:
                    row["audit"] = audit_package(reports, "counter", "assigned", pkg)
                else:
                    imports = {"silver_output_libc", "silver_runtime"}
                    row["audit"] = audit_reports(reports, {"main", "silver_io", "silver_arguments"} | imports,
                                                 imports, indexed_main=True)
                row["reports"] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                  for p in sorted(reports.glob("*.spark"))}
                run = subprocess.run([exe], capture_output=True, timeout=10, check=True)
                assert (run.stdout, run.stderr) == (expected, b"")
                row["stdout"] = run.stdout.decode()
            print(name, row["check"], row["compile"], flush=True)
            (out / "boundary.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
