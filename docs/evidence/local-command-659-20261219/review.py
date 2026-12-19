"""Check captures against their sources, proof reports and expected behavior."""
import json
from pathlib import Path
import re
import subprocess
import sys
from xml.etree import ElementTree

from measure import HERE, OPTIONS, digest, live_source
from play import check, exercise, SCRIPTS


def reports(path, script):
    units = {"main~1", "silver_io", "silver_arguments", "silver_output_libc", "silver_runtime"} if script else {
        "main", "console", "silver_io", "silver_output_libc"}
    check({p.stem for p in path.glob("*.spark")} == units, "units")
    info = {}
    warnings = []
    for unit in sorted(units):
        data = json.loads((path / (unit + ".spark")).read_bytes())
        check(data["progress"] == "PROGRESS_PROOF" and data["stop_reason"] == "STOP_REASON_NONE"
              and not any(data[k] for k in ("skip_proof", "skip_flow_proof", "pragma_assume")), unit)
        if not script:
            io_imports = {"Silver_Output_Libc.Put_Byte", "Silver_Output_Libc.Flush",
                          "Silver_Output_Libc.Set_Exit_Status"}
            owned, imported, references = {
                "main": ({"Main"}, set(), {"Console.Read_Line", "Silver_IO.Put_Line"}),
                "console": ({"Console", "Console.Read_Line"}, {"Console.Read_Byte"}, set()),
                "silver_io": ({"Silver_IO", "Silver_IO.Put_Line", "Silver_IO.Put"}, set(), io_imports),
                "silver_output_libc": ({"Silver_Output_Libc"}, io_imports, set()),
            }[unit]
            names = {k: v["name"] for k, v in data["entities"].items()}
            check(len(names) == len(set(names.values()))
                  and set(names.values()) == owned | imported | references, names)
            check(data["spark"] == {k: "spec" if v in imported else "all"
                                    for k, v in names.items() if v not in references}, unit)
        for entry in data["proof"]:
            check(entry["severity"] == "info" and entry["how_proved"] == "prover", entry)
        for entry in data["flow"]:
            check(entry["how_proved"] == "flow", entry)
            if entry["severity"] != "info":
                check(entry["severity"] == "warning" and entry["rule"] == "INEFFECTIVE"
                      and entry["file"] == "main.adb", entry)
                warnings.append(entry["message"]["text"])
        info[unit] = dict(flow=sum(e["severity"] == "info" for e in data["flow"]),
                          proof=len(data["proof"]))
    names = ["Status"] if script else ["Line", "N", "Status"]
    check(sorted(warnings) == [f'initialization of "{x}" has no effect' for x in names], warnings)
    orders = list(path.glob("*.gnat-json"))
    sessions = list(path.glob("*/why3session.xml"))
    check(orders and {p.stem for p in orders} == {p.parent.name for p in sessions}, "sessions")
    goals = [g for p in sessions for g in ElementTree.parse(p).iter("goal")]
    check(goals and all(g.get("proved") == "true" for g in goals), "Why3 goals")
    run, = json.loads((path / "gnatprove.sarif").read_bytes())["runs"]
    job, = run["invocations"]
    check(job["exitCode"] == 0 and job["executionSuccessful"], job)
    project = path.parents[1] / "program.gpr" if script else path.parents[2] / "probe.gpr"
    prefix = f"gnatprove -P {project} "
    check(job["commandLine"].startswith(prefix), "proof project")
    options = job["commandLine"][len(prefix):].split()
    total = sum(v["flow"] + v["proof"] for v in info.values())
    check(re.search(rf"^Total\s+{total}\s", (path / "gnatprove.out").read_text(), re.M), "summary")
    if not script:
        check(options == OPTIONS, options)
        check(info["console"] == {"flow": 5, "proof": 12}, info)
    return dict(by_unit=info, warnings=warnings, why3_goals=len(goals), orders=len(orders),
                largest_order_bytes=max(p.stat().st_size for p in orders),
                spark_bytes=sum(p.stat().st_size for p in path.glob("*.spark")),
                version=run["tool"]["driver"]["version"], options=options)


def verify(root, captured, out):
    sys.path.insert(0, str(root))
    from scripts.check_evidence import audit_reports

    silver = root / ".silver/linux-x86_64/compiler/bin/silver"
    prover = root / ".silver/linux-x86_64/image-tools/bin/gnatprove"
    result = {}
    for game in ("rooms", "key"):
        original = (HERE / f"{game}.adb").read_text(encoding="ascii")
        for mode in ("script", "live"):
            script = mode == "script"
            case = game + "-" + mode
            folder = captured / case
            work, path = map(Path, (folder / "paths.txt").read_text().splitlines())
            data = json.loads((folder / "capture.json").read_bytes())
            check(data["silver"] == digest(silver) and data["gnatprove"] == digest(prover), case)
            expected = original if script else live_source(original, "Console")
            check((work / "main.adb").read_bytes() == expected.encode("ascii"), case)
            code = re.sub(r'"[^"]*"|--[^\n]*|/=', '', expected)
            check(not re.search(r'[&+*/-]|\b(?:abs|mod|rem)\b', code, re.I), "charged operator")
            for src in work.glob("*.ad?"):
                if src.name != "main.adb":
                    base = HERE if src.stem == "console" else root / "src"
                    check(src.read_bytes() == (base / src.name).read_bytes(), src)
            data.update(reports(path, script))
            if script:
                data["silver_audit"] = audit_reports(
                    path, {"main", "silver_io", "silver_arguments", "silver_output_libc", "silver_runtime"},
                    {"silver_output_libc", "silver_runtime"}, indexed_main=True, application_kind="assigned")
            else:
                check(digest(work / "probe.gpr") == digest(HERE / "probe.gpr"), "probe project")
                # Keep the Silver context, change only the script to an unavailable call.
                witness = out / f"{game}-read.adb"
                witness.write_text(live_source(original, "Silver_IO"))
                control = out / f"{game}-noop.adb"
                control.write_text(witness.read_text().replace("Silver_IO.Read_Line (Line, N, Status);",
                                                               "null;"))
                run = subprocess.run([silver, "check", control], capture_output=True, timeout=5)
                check(run.returncode == 0 and run.stdout == b"Accepted: silver.\n" and not run.stderr, run)
                data["accepted_noop_bytes"] = control.stat().st_size
                for f in (witness, work / "main.adb"):
                    run = subprocess.run([silver, "check", f], capture_output=True, timeout=5)
                    check(run.returncode == 2 and run.stdout.startswith(b"Rejected:") and not run.stderr, run)
                data["rejected_read_bytes"] = witness.stat().st_size
            data["main_bytes"] = len(expected)
            data["passed"] = exercise(work / "bin/main", game, mode)
            data["reply"] = SCRIPTS[game][1].decode("ascii")
            files = [*work.glob("*.ad?"), *work.glob("*.gpr"), *path.glob("*.spark"),
                     path / "gnatprove.sarif", path / "gnatprove.out", work / "bin/main"]
            check(data["sha256"] == {p.name: digest(p) for p in files}, "changed capture")
            result[case] = data
            print(case, data["by_unit"], len(data["passed"]), flush=True)
    (out / "results.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")


if __name__ == "__main__":
    verify(*(Path(s).resolve() for s in sys.argv[1:]))
