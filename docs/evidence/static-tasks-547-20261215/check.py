#!/usr/bin/env python3
"""Check the retained #547 runs and compare their condensed record."""
import argparse
from datetime import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess

from review import fixtures

PACKET = Path(__file__).resolve().parent
CHECKOUT = PACKET.parents[2]
CASES = {
    "pair": ("20261215T013652-49e32bbee4a5", "20261215T013739-e17741550cea", 72),
    "single": ("20261215T013759-caebae72339e", "20261215T013854-15793ca28bd4", 69),
    "shared": ("20261215T013826-2128fd0b4bfb", "20261215T013923-7968d147e083", 71),
}
AUTHOR = ("main.adb", "protected_example.ads", "protected_example.adb")
SUPPORT = (
    "silver_arguments.adb", "silver_arguments.ads", "silver_io.adb",
    "silver_io.ads", "silver_output_libc.ads", "silver_runtime.ads",
)
RUNTIME_UNITS = (
    "system.ads", "s-osinte.ads", "s-parame.ads", "s-parame.adb", "s-secsta.ads",
    "s-stalib.adb", "s-taprob.adb", "s-taprop.adb", "s-tarest.adb", "s-tarest.ads",
)
REPORTS = Path("obj/explore/application/gnatprove")


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def run_record(runs, run_id, case, kind, expected_inputs):
    directory = runs / run_id
    journal = directory / "events.jsonl"
    events = list(map(json.loads, journal.read_text().splitlines()))
    assert all(event["run_id"] == run_id for event in events)
    started, = (event for event in events if event["event"] == "started")
    prepared, = (event for event in events if event["event"] == "prepared")
    command, = (event for event in events if event["event"] == "command")
    phase, = (event for event in events if event.get("phase") == "native-tool"
              and event["event"] == "phase-end")
    finished, = (event for event in events if event["event"] == "finished")
    assert started["host"] == "linux-x86_64" and started["task"] == "#547"
    assert started["kind"] == kind and started["available_cpus"] == 8
    assert started["cpu_affinity"] == [0, 1, 2, 3]
    assert started["allocation"]["workers"] == dict(actual=4, automatic=4, requested=4)
    assert phase["returncode"] == 0 and finished["outcome"] == "success"
    assert prepared["inputs"].get("experimental_proof", False) == (kind == "tool-gnatprove")
    assert command["command"][-1] == "-j4"
    job = "proof" if kind == "tool-gnatprove" else "build"
    launcher = case.parents[1] / "launcher" / f"{case.name}-{job}-{run_id}.json"
    launch = read_json(launcher)
    assert launch["returncode"] == 0 and launch["run_id"] == run_id
    assert launch["launcher_command"][:3] == ["taskset", "-c", "0-3"]
    declared = launch["launcher_command"]
    assert {declared[i + 1] for i, arg in enumerate(declared) if arg == "--input"} == set(expected_inputs)
    begin = declared.index("--")
    expected_command = [*declared[begin + 1:], "-j4"]
    assert declared[begin + 1:] == prepared["inputs"]["arguments"]
    assert command["command"][-len(expected_command):] == expected_command
    hashes = prepared["inputs"]["inputs_sha256"]
    assert {path: hashes[path] for path in expected_inputs} == expected_inputs
    executable = prepared["inputs"]["executable"]
    assert sha256(Path(executable["path"])) == executable["sha256"]
    log = directory / "native.log"
    assert f"-gnatec={case / 'ravenscar.adc'}" in log.read_text()
    return {
        "id": run_id, "prepared_fingerprint": prepared["fingerprint"],
        "managed_seconds": finished["duration_seconds"], "launcher_seconds": launch["duration_seconds"],
        "native_end_utc": phase["utc"], "journal_sha256": sha256(journal),
        "native_log_sha256": sha256(log), "launcher_sha256": sha256(launcher),
    }, prepared["inputs"]["tools"]


def check_binding(case, build_log, proof, workers):
    native = case / "out/obj/native"
    binder = native / "b__main~1.adb"
    source = binder.read_text()
    assignments = {
        "Main_Priority": "-1", "Default_Stack_Size": "-1", "Locking_Policy": "'C'",
        "Task_Dispatching_Policy": "'F'", "Partition_Elaboration_Policy": "'S'",
        "Detect_Blocking": "1", "Binder_Sec_Stacks_Count": str(workers + 1),
        "Default_Secondary_Stack_Size": "System.Parameters.Runtime_Default_Sec_Stack_Size",
    }
    for name, value in assignments.items():
        assert f"{name} := {value};" in source
    calls = ("Protected_Example'Elab_Spec;", "Protected_Example'Elab_Body;",
             "Activate_All_Tasks_Sequential;", "adainit;", "Ada_Main_Program;", "adafinal;")
    positions = [source.index("      " + call + "\n") for call in calls]
    assert positions == sorted(positions)
    executable = case / "out/bin/native/main"
    log = build_log.read_text()
    assert f"/bin/gnatbind -o b__main~1.adb {native / 'main~1.ali'} " in log
    assert f"-o {executable.parent}//main" in log and "libgnarl.a" in log and "libgnat.a" in log
    assert str(case / "src/main.adb") in log and str(case / "src/protected_example.adb") in log
    assert "silver_io.adb" not in log and "silver_arguments.adb" not in log
    checksums = {}
    for unit in ("main~1.ali", "protected_example~1.ali"):
        proof_ali, native_ali = proof / unit, native / unit
        assert proof_ali.read_bytes() == (proof / "phase1" / unit).read_bytes()
        for path in (proof_ali, native_ali):
            for line in path.read_text().splitlines():
                row = line.split()
                if row[:1] == ["D"] and row[1] in AUTHOR:
                    assert checksums.setdefault(row[1], row[3]) == row[3]
    assert set(checksums) == set(AUTHOR)
    symbols = subprocess.check_output(["nm", "-S", str(native / "b__main~1.o")], text=True)
    size, = re.findall(r"^\w+ (\w+) b ada_main__sec_default_sized_stacks$", symbols, re.M)
    return {
        "assignments": assignments, "author_dependency_ali_checksums": checksums,
        "binder_secondary_stack_array_bytes": int(size, 16),
        "sha256": {name: sha256(native / name) for name in (
            binder.name, "b__main~1.ads", "b__main~1.ali", "b__main~1.o", "main~1.ali",
            "protected_example~1.ali", "protected_example~1.o", "main~1.bexch",
        )},
    }


def check_observation(case, build, workers):
    raw = case / "observation.json"
    record = read_json(raw)
    executable = case / "out/bin/native/main"
    assert record["executable"] == str(executable)
    build_end = datetime.fromisoformat(build["native_end_utc"]).timestamp()
    assert abs(executable.stat().st_mtime - build_end) < 1
    assert executable.stat().st_mtime < raw.stat().st_mtime
    assert record["seconds_requested"] == 1 and record["elapsed_seconds"] >= 1
    assert record["alive_at_deadline"] and record["harness_signal"] == "SIGTERM"
    assert record["returncode"] == -15 and record["stdout"] == record["stderr"] == ""
    assert record["observer_affinity"] == record["application_affinity_requested"] == [0]
    counts, policies, effective_uids, effective_capabilities = set(), set(), set(), set()
    samples = record.pop("samples")
    for sample in samples:
        counts.add(len(sample["threads"]))
        for thread in sample["threads"]:
            assert thread["affinity"] == [0]
            # Following the comm field, the first item is proc(5) stat field 3.
            fields = thread["stat"].rsplit(") ", 1)[1].split()
            policies.add(int(fields[38]))
            status = dict(line.split(":", 1) for line in thread["status"].splitlines())
            effective_uids.add(int(status["Uid"].split()[1]))
            effective_capabilities.add(int(status["CapEff"].strip(), 16))
    assert counts == {workers + 1} and policies == {0}
    assert effective_uids == {1000} and effective_capabilities == {0}
    record["executable"] = str(executable.relative_to(case))
    return dict(record, sample_count=len(samples),
                thread_counts=sorted(counts), linux_sched_policy=sorted(policies),
                effective_uid=1000, effective_capabilities=0,
                executable_sha256_at_collection=sha256(executable), raw_sha256=sha256(raw))


def collect(primary):
    probes = primary / "tmp/task-coordination-418/probes"
    installed = primary / "tmp/receipt-native-532"
    runs = primary / ".git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs"
    observer = Path("docs/evidence/ravenscar-feasibility-421-20261122/observe.py")
    observer_hash = sha256(CHECKOUT / observer)
    assert observer_hash == sha256(primary / observer)
    runtime = {name: sha256(probes / "runtime" / name) for name in SUPPORT}
    for name, digest in runtime.items():
        assert digest == sha256(CHECKOUT / "src" / name) == sha256(installed / "src" / name)
        assert digest == sha256(PACKET.parent / "protected-objects-508-20261211/runtime" / name)
    result = {"observer": {"path": str(observer), "sha256": observer_hash},
              "silver_runtime_sha256": runtime, "cases": {}}
    tools = None
    for name, (proof_id, build_id, total) in CASES.items():
        case = probes / "cases" / (name + "-production-io")
        archived = PACKET / "cases" / case.name
        files = [Path("probe.gpr"), Path("ravenscar.adc"), *(Path("src", x) for x in AUTHOR)]
        hashes = {str(path): sha256(case / path) for path in files}
        assert hashes == {str(path): sha256(archived / path) for path in files}
        inputs = {str(case / path): digest for path, digest in hashes.items()}
        inputs.update({str(probes / "runtime" / path): digest for path, digest in runtime.items()})
        proof, proof_tools = run_record(runs, proof_id, case, "tool-gnatprove", inputs)
        build, build_tools = run_record(runs, build_id, case, "tool-gprbuild", inputs)
        assert proof_tools == build_tools and (tools is None or tools == proof_tools)
        tools = proof_tools
        reports = case / "out" / REPORTS
        retained = runs / proof_id / "exploratory-evidence/0" / REPORTS
        report_files = sorted(retained.iterdir())
        assert {path.name for path in report_files} == {
            "gnatprove.out", "gnatprove.sarif", "main~1.spark", "protected_example~1.spark",
            "silver_arguments.spark", "silver_io.spark", "silver_output_libc.spark", "silver_runtime.spark",
        }
        artifacts = {path.name: sha256(path) for path in report_files}
        assert artifacts == {path.name: sha256(reports / path.name) for path in report_files}
        summary, = re.findall(r"^Total\s+.*$", (reports / "gnatprove.out").read_text(), re.M)
        assert int(summary.split()[1]) == total and summary.split()[-2:] == [".", "."]
        application = {}
        for unit in ("main~1.spark", "protected_example~1.spark"):
            doc = read_json(reports / unit)
            application[unit] = {"bytes": (reports / unit).stat().st_size, **{
                field: len(doc[field]) for field in ("entities", "assumptions", "proof", "flow", "warn_error")}}
        workers = len(fixtures[name])
        build_log = runs / build_id / "native.log"
        result["cases"][name] = {
            "probe_files_sha256": hashes,
            "author_source_bytes": sum((case / "src" / path).stat().st_size for path in AUTHOR),
            "proof": proof, "build": build, "summary": " ".join(summary.split()),
            "reports_sha256": artifacts, "application_reports": application,
            "application_final_and_phase1_ali_sha256": {
                unit: sha256(reports / unit) for unit in ("main~1.ali", "protected_example~1.ali")},
            "task_and_action_why_sha256": {path.name: sha256(path) for path in sorted(reports.glob("protected_example*.gnat-json"))},
            "protected_and_task_object_representation": read_json(reports / "data_representation/protected_example.ads.json"),
            "binder": check_binding(case, build_log, reports, workers),
            "observation": check_observation(case, build, workers),
        }
    for value in tools.values():
        assert sha256(Path(value["path"])) == value["sha256"]
    overlay = installed / ".silver/linux-x86_64/image-tools"
    assert sha256(overlay / "bin/gnatprove") == tools["gnatprove"]["sha256"]
    assert sha256(overlay / "libexec/spark/bin/gnat2why") == tools["gnat2why"]["sha256"]
    gcc = Path(tools["gcc"]["path"])
    library, = gcc.parents[1].glob("lib/gcc/x86_64-pc-linux-gnu/16.1.0")
    result["native_gnat_runtime_sha256"] = {
        path: sha256(library / path) for path in (
            *("adainclude/" + unit for unit in RUNTIME_UNITS),
            "adalib/libgnarl.a", "adalib/libgnat.a",
        )}
    result["installed_tools"] = {name: {
        "version_first_line": value.get("version", "").split("\n", 1)[0],
        "sha256": value["sha256"],
    } for name, value in tools.items()}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary_checkout", type=Path)
    parser.add_argument("--print-record", action="store_true")
    args = parser.parse_args()
    result = collect(args.primary_checkout.resolve())
    if args.print_record:
        print(json.dumps(result, indent=2) + "\n", end="")
    else:
        assert result == read_json(PACKET / "records.json")
        print("Verified the three #547 records against the retained evidence")
