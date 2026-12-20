"""Check #705 inputs locally or replay the archived #667 evidence audit on its host."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path.cwd()
sys.path.insert(0, str(ROOT))
HOST = "linux-x86_64"
ARCHIVE = ROOT / "docs/evidence/line-input-667-20261219"
RECEIPT = Path(__file__).with_name("receipt.json")
NATIVE = "20261220T034646-4a3831f00d92"
LEAN = "20261220T034341-9dab65802cda"
PROOF = Path(".silver") / HOST / "proof"
LIB = Path(".lake/build/lib/lean")
DIST = Path(".tools") / HOST / "lean"


def check(ok, label):
    if not ok:
        raise ValueError(label)


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify(path, expected):
    check(sha(path) == expected, f"digest mismatch at {path}")


def summary(files):
    digest = hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()
    return {"files": len(files), "sha256": digest}


def regular_files(base):
    check(base.is_dir() and not base.is_symlink(), base)
    for path in base.rglob("*"):
        check(not path.is_symlink(), f"unexpected link {path}")
        if path.is_dir() or (base.parent == ROOT and "__pycache__" in path.parts):
            continue
        check(path.is_file(), path)
        yield path


def project():
    from scripts.check_lean import CANDIDATES

    paths = [p for top in ("src", "scripts", "proof") for p in regular_files(ROOT / top)]
    paths.extend([ROOT / "alire.toml", ROOT / "silver.gpr"])
    files = {str(p.relative_to(ROOT)): sha(p) for p in paths}
    common = {k: v for k, v in files.items() if k.startswith(("src/", "scripts/"))}
    native = {k: files[k] for k in ("alire.toml", "silver.gpr", "proof/silver_proof_containers.gpr")}
    native.update(common)
    workspace = {k[6:]: v for k, v in files.items() if k.startswith("proof/")
                 and (k.endswith(".lean") or k == "proof/lean-toolchain")}
    lean = {"proof/" + k: v for k, v in workspace.items() if Path(k) not in CANDIDATES}
    lean["proof/generate_source_certificate.py"] = files["proof/generate_source_certificate.py"]
    lean.update(common)
    check(set(files) == set(native) | set(lean) | {"proof/" + k for k in workspace},
          "uncovered project path")
    return files, native, lean, workspace


def records(directory, saved, kind):
    artifacts = ("events.jsonl", "native.log") if kind == "prove" else saved["receipts"]
    for name in artifacts:
        verify(directory / name, saved["receipts"][name])
    rows = [json.loads(line) for line in (directory / "events.jsonl").read_bytes().splitlines()]
    start, end = rows[0], rows[-1]
    check(all(r["run_id"] == directory.name for r in rows), "run ID")
    check(start["event"] == "started" and start["kind"] == kind
          and start["task"] == "#667" and start["host"] == HOST, "run header")
    check(end["event"] == "finished" and end["outcome"] == "success"
          and end["returncode"] in (None, 0) and not end["failure_keys"], "run completion")
    check(start["workers"] == saved["workers"] == len(set(start["cpu_affinity"])) <= 8,
          "run allocation")
    return rows, Path(start["worktree"]["resolved"])


def hashed(root, names):
    return {name: sha(root / name) for name in names}


def cache(stage, live):
    ws = stage / PROOF
    check((ws.parent / "src").resolve(strict=True) == (stage / "src").resolve(strict=True),
          "workspace source link")
    check((ws / LIB).resolve() == ws / LIB, "linked object directory")
    tools = hashed(stage, live["tools_sha256"])
    check(tools == live["tools_sha256"], "Lean and Lake binaries")
    # Check every file in the import directory, including the top-level Silver module.
    paths = list(regular_files(ws / LIB))
    all_files = {str(p.relative_to(ws)): sha(p) for p in paths}
    objects = {k: v for k, v in all_files.items() if ".olean" in k}
    other = {k: v for k, v in all_files.items() if k not in objects}
    modules = {k.removesuffix(".olean") for k in objects if k.endswith(".olean")}
    check(modules == {str(LIB / m.replace(".", "/")) for m in live["modules"]}, "module inventory")
    check(objects == live["artifacts_sha256"], "archived .olean files and sidecars")
    covered = set()
    for module in modules:
        trace = module + ".trace"
        covered.add(trace)
        outputs = read(ws / trace)["outputs"]
        outputs_here = outputs["o"] + [outputs["i"]] + [outputs[x] for x in ("r", "rs") if x in outputs]
        for output in outputs_here:
            code, sep, suffix = output.partition(".")
            target = module + "." + suffix
            sidecar = target + ".hash"
            check(sep and target in all_files and sidecar in all_files, target)
            check((ws / sidecar).read_text().strip() == code, f"trace/sidecar {target}")
            covered.update((target, sidecar))
    check(covered == set(all_files), "unexpected cache files or missing trace outputs")
    dist = stage / DIST
    libraries = {p.name: sha(p) for p in (dist / "lib/lean").glob("*.so")}
    check("libleanshared.so" in libraries, "Lean runtime")
    return {"historical_objects": summary(objects), "additional_files_now": summary(other),
            "file_types": dict(Counter("".join(p.suffixes) for p in paths)),
            "tool_directory_is_link": dist.is_symlink(), "shared_libraries_now": summary(libraries)}


def attempts(nodes):
    for node in nodes:
        if node["proof_attempts"]:
            yield node["proof_attempts"]
        for children in node["transformations"].values():
            yield from attempts(children)


def profile(report, target):
    selected = """Accepts Tokens Normalized Allowed_Source Within_Work_Budget Skip_At
        Name_After Fixed_After Match_Token Take_Token New_Name_Allowed Formal_Type_At
        Subtype_Declaration_At Scalar_Declaration_At Procedure_Parameter_Step
        Procedure_Parameters_Model Procedure_Parameters_At Procedure_Declaration_At
        Procedure_Body_At Declaration_At Declarations_At Read_Declarations Step
        Read_Body Expand_Body Read_Statements Scan_Step Scan_Suffix Form_Result
        Procedure_Model Read_Form Local_Procedures""".split()
    check(not any(report[k] for k in ("skip_flow_proof", "skip_proof", "pragma_assume")),
          "skipped Output_Profile analysis")
    check(Counter(report["spark"].values()) == target["spark_modes"]
          and set(report["spark"].values()) == {"all"}, "SPARK coverage")
    by_name = {report["entities"][key]["name"]: key for key in report["spark"]}
    names = {int(k): v["name"] for k, v in report["entities"].items()}
    flow, proof = Counter(), Counter()
    groups = 0
    post = {}
    for section, count, method in (("flow", flow, "flow"), ("proof", proof, "prover")):
        check(len(report[section]) == target[section], section)
        for row in report[section]:
            check(row["severity"] == "info" and row["how_proved"] == method
                  and not row.get("suppressed") and not row.get("justified"), row["msg_id"])
            count[row["entity"]] += 1
            if section == "flow":
                continue
            batches = list(attempts(row["check_tree"]))
            check(batches and all(any(x["result"] == "Valid" for x in group.values())
                                  for group in batches), row["msg_id"])
            groups += len(batches)
            if row["rule"] == "VC_POSTCONDITION":
                post.setdefault(row["entity"], []).append(row)
    result = {}
    for name in selected:
        key = by_name["Silver_Output_Profile." + name]
        i = int(key)
        sloc, = report["entities"][key]["sloc"]
        line = (ROOT / "src" / sloc["file"]).read_text().splitlines()[sloc["line"] - 1]
        check(line[sloc["column"] - 1:].startswith(name) and flow[i] > 0, name)
        result[name] = [sloc["file"][-1], sloc["line"], flow[i], proof[i],
                        [row["check_line"] for row in post.get(i, [])]]
    export = {}
    for name in ("Read_Form", "Local_Procedures"):
        i = int(by_name["Silver_Output_Profile." + name])
        row, = post[i]
        group, = attempts(row["check_tree"])
        claim, = [r for r in report["assumptions"]
                  if r["claim"] == {"arg": i, "predicate": "CLAIM_POST"}]
        deps = sorted(names[a["arg"]] for a in claim["assumptions"] if a["predicate"] == "CLAIM_POST")
        export[name] = {"check": [row["check_file"], row["check_line"], row["check_col"]],
                        "results": {k: v["result"] for k, v in group.items()}, "post_dependencies": deps}
    check(export["Local_Procedures"]["post_dependencies"] == ["Silver_Output_Profile.Read_Form"],
          "selector dependency")
    return {"proof_attempt_groups": groups, "entities": result, "export": export}


def native_run(runs, saved, project_inputs):
    directory = runs / NATIVE
    rows, tree = records(directory, saved, "prove")
    data = directory / "proof-evidence"
    review = tree.parents[2] / "local-input-661/driver/focused-review.json"
    verify(review, saved["receipts"]["focused-review.json"])
    for name in ("proof-inputs.json", "proof-provenance.json"):
        verify(data / name, saved["receipts"][name])
    prepared, = [r["inputs"] for r in rows if r["event"] == "prepared"]
    command, = [r["command"] for r in rows if r["event"] == "command"]
    inputs = read(data / "proof-inputs.json")
    check(rows[0]["scope"] == ["compiler"] and prepared["mode"] == inputs["mode"] == "full"
          and inputs["host"] == HOST, "full compiler scope")
    check(inputs["command"] == command[command.index("gnatprove"):]
          and saved["command"] == [v.replace(str(tree), "<checkout>") for v in inputs["command"]],
          "GNATprove command")
    check(inputs["initial_state"] == saved["initial_state"], "initial solver state")
    check(read(data / "proof-provenance.json") ==
          dict(inputs, complete=True, reports_sha256=saved["reports_sha256"]), "full provenance")
    hashes = inputs["inputs_sha256"]
    check(hashes == prepared["inputs_sha256"] and len(hashes) == saved["inputs"]
          and {p: h for p, h in hashes.items() if not p.startswith(".")} == project_inputs,
          "native inputs")
    for path, digest in hashes.items():
        verify(tree / path, digest)
    check(inputs["tools"] == prepared["tools"] and set(inputs["tools"]) == set(saved["tools"]),
          "native tool inventory")
    for key, tool in inputs["tools"].items():
        verify(Path(tool["path"]), tool["sha256"])
        check(all(tool[k] == v for k, v in saved["tools"][key].items()), key)
        if "version" in tool:
            check(hashlib.sha256(tool["version"].encode()).hexdigest() == tool["version_sha256"], key)
    check({p.name for p in data.iterdir()} ==
          set(saved["reports_sha256"]) | {"proof-inputs.json", "proof-provenance.json"}, "report set")
    for name, digest in saved["reports_sha256"].items():
        verify(data / name, digest)
    from scripts.check_evidence import audit_sources
    stats = audit_sources(tree / "src", data, tree / ".silver" / HOST / "generated",
                          effective_command=inputs["command"])
    check(stats == saved["audit"], "complete report audit")
    return {"inputs": summary(hashes), "reports": summary(saved["reports_sha256"]),
            "tools": len(inputs["tools"]), "statistics": stats,
            "profile": profile(read(data / "silver_output_profile.spark"),
                               saved["units"]["silver_output_profile"])}


def lean_run(runs, saved, shared, workspace):
    directory = runs / LEAN
    rows, stage = records(directory, saved, "lean")
    live = read(directory / "lean-evidence.json")
    inputs = rows[0]["inputs"]
    check(live["run_id"] == LEAN and rows[0]["scope"] == inputs["scope"] == live["scope"] == "complete"
          and live["targets"] == saved["targets"] == ["Silver.Audit"]
          and live["mode"] == "incremental" and not live["clean_build"]
          and live["kernel_recheck"] is None and live["axiom_audit"] == "passed", "Lean scope")
    phases = [(r["phase"], r["exit_code"]) for r in rows if r["event"] == "phase_finished"]
    check(phases == [(p["phase"], p["exit_code"]) for p in live["phases"]] ==
          [("build", 0), ("audit", 0)], "Lean phases")
    check(live["commands"] == [r["command"] for r in rows if r["event"] == "phase_started"],
          "Lean commands")
    check(live["tools_sha256"] == inputs["tools"] == saved["tools"]
          and live["lean_version"] == saved["toolchain"] and live["host"] == HOST, "Lean tools")
    check(live["inputs_sha256"] == inputs["sources"] == shared
          and saved["inputs_digest"] == live["inputs_digest_sha256"] == summary(shared)["sha256"],
          "shared Lean inputs")
    check(Path(live["workspace"]) == PROOF and Path(inputs["workspace"]) == stage / PROOF
          and live["workspace_inputs_sha256"] == workspace, "workspace manifest")
    for path, digest in shared.items():
        verify(stage / path, digest)
    for path, digest in workspace.items():
        file = stage / PROOF / path
        check(file.resolve() == file, f"linked workspace file {file}")
        verify(file, digest)
    text = (directory / "lean-proof.log").read_text()
    check(live["log_sha256"] == saved["receipts"]["lean-proof.log"], "log identity")
    audit, = re.findall(r"^Silver axiom audit passed: (\d+) declarations; foundations: \[([^]]+)\]$",
                        text, re.M)
    check(int(audit[0]) == saved["declarations"] and audit[1].split(", ") == saved["foundations"],
          "Lean axiom audit")
    names = sorted(".".join(Path(k).with_suffix("").parts) for k in workspace
                   if k.endswith(".lean") and k != "lakefile.lean")
    check(names == live["modules"] == sorted(re.findall(r"^SILVER_MODULE (\S+)$", text, re.M))
          and len(names) == saved["modules"] and len(live["artifacts_sha256"]) == saved["artifacts"],
          "audited project modules")
    return {"modules": len(names), "declarations": int(audit[0]), "cache": cache(stage, live)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--disk", type=Path, metavar="RUNS", help="verify original registry and workspaces")
    parser.add_argument("--write", action="store_true", help="collect the receipt from disk")
    args = parser.parse_args()
    check(not args.write or args.disk, "--write requires --disk")
    n, l = read(ARCHIVE / "native.json"), read(ARCHIVE / "lean-complete.json")
    check(n["run"] == NATIVE and l["run"] == LEAN and n["pin"] == l["revision"]
          and n["host"] == l["host"] == HOST, "run selection")
    files, native, lean, workspace = project()
    check(len(native) == n["git_bound_inputs"] and len(workspace) == l["workspace_inputs"]
          and len(lean) == l["inputs"] and summary(lean)["sha256"] == l["inputs_digest"],
          "project vs #667")
    local = {"revision": n["pin"], "host": HOST, "native_run": NATIVE, "lean_run": LEAN,
             "records": hashed(ARCHIVE, ["native.json", "lean-complete.json"]),
             "all": summary(files), "native": summary(native), "lean": summary(lean),
             "workspace": summary(workspace)}
    if not args.write:
        saved = read(RECEIPT)
        check(saved["project"] == local, "project inputs or tracked #667 receipts changed")
        old, proof = saved["native"], saved["lean"]
        check(old["statistics"] == n["audit"] and old["reports"] == summary(n["reports_sha256"])
              and old["inputs"]["files"] == n["inputs"] and old["tools"] == len(n["tools"]),
              "native receipt totals")
        check(proof["modules"] == l["modules"] and proof["declarations"] == l["declarations"]
              and proof["cache"]["historical_objects"]["files"] == l["artifacts"], "Lean totals")
    print(f"Checked {len(files)} project paths and both #667 records", flush=True)
    if not args.disk:
        return
    result = {"project": local, "native": native_run(args.disk, n, native),
              "lean": lean_run(args.disk, l, lean, workspace)}
    if args.write:
        RECEIPT.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    else:
        check(result == saved, "disk evidence differs from receipt")
    print("Verified native reports and tools, Lean inputs, audit, tools and import directory")


if __name__ == "__main__":
    main()
