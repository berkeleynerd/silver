"""Reconcile physical source sites, SPARK reports, Why3 sessions and solver dispatch.
Run with Python assertions enabled. Measured fixtures only.
"""
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import sys
import xml.etree.ElementTree as ET

from inventory import inventory


def load(p):
    return json.loads(p.read_text())


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def metrics(path):
    text = path.read_text()
    stripped = re.sub(r";[^\n]*", "", text)
    terms = re.findall(r"\(|\)|[^\s()]+", stripped)
    assert terms.count("(") == terms.count(")") and terms.count("check-sat") == (2 if "cvc5_counterexample.drv" in text else 1)
    goal = text.split(";; Goal")[-1]
    return dict(queries=terms.count("check-sat"), sha256=sha(path), bytes=path.stat().st_size, tokens=len(terms),
                assertions=terms.count("assert"), definitions=terms.count("define-fun"),
                goal_implications=goal.count("(=>"), forall=terms.count("forall"),
                defining_axioms=text.count('__def_axiom"'), post_axioms=text.count('__post_axiom"'))


def dispatch(root):
    out = []
    saved = root / "obj/explore/measure/gnatprove"
    for p in sorted((root / "capture").glob("*.json")):
        data = load(p)
        binary = data["solver"]
        args = data.pop("argv")
        name = Path(args.pop()).name
        path = (root if name == "goal.smt2" else saved) / name
        capture = p.with_suffix(".smt2")
        if capture.exists():
            assert capture.read_bytes() == path.read_bytes()
        else:
            assert name.endswith(".psmt2") and binary == "alt-ergo"
        assert data["exit"] == 0 and data["merged"] and not p.with_suffix(".err").read_bytes()
        log = p.with_suffix(".out").read_text()
        result = re.search(r"^(sat|unsat|unknown)$", log, re.M)[1]
        step = re.search(r"(?:resource::resourceUnitsUsed = |:rlimit-count +|\()(\d+)(?: steps\)|$)", log, re.M)
        solver = {"cvc5": "CVC5" if args[0].startswith("--rlimit") else "CVC5_CE",
                  "z3": "Z3", "alt-ergo": "altergo"}[binary]
        out.append(dict(data, name=name, solver=solver, args=args, result=result,
                        steps=int(step[1]), copied_at_dispatch=capture.exists(), **metrics(path)))
    return out


def check(root):
    row = load(root / "run.json")
    assert row["label"] == root.name
    assert all(sha(root / name) == value for name, value in row["input_sha256"].items())
    assert row["log_sha256"] == sha(root / "log")
    sites = inventory(root)
    ranges = {line: name for file, line, rule, name in sites if rule == "range"}
    target = next(line for line, name in ranges.items() if name == "Update")
    assert sorted(ranges) == row["range_lines"]
    focus = row["mode"] == "focus"
    if focus:
        ranges = {target: "Update"}
    orders = root / "obj/explore/measure/gnatprove"
    tasks = dispatch(root)
    assert len(tasks) == row["dispatch"]
    saved = sorted(orders.glob("*.smt2"))
    sessions = sorted(orders.glob("*/why3session.xml"))
    spark = sorted(orders.glob("*.spark"))
    work = sorted(orders.glob("*.gnat-json"))
    held = [f for f in orders.rglob("*") if f.is_file()]
    sizes = lambda files: sum(p.stat().st_size for p in files)
    row.update(saved=len(saved), source_sites=dict(Counter(item[2] for item in sites)),
               orders=len(work), order_bytes=sizes(work), max_order=max(f.stat().st_size for f in work),
               report_bytes=sizes(spark), retained_object_bytes=sizes(held), file_count=len(held),
               session_bytes=sizes(sessions), saved_task_bytes=sizes(saved), target=target)
    # A stopped process may leave the input copy but no wait4 result or session.
    if row["stop"]:
        assert row["exit"] and len(saved) == 1 and not tasks and not sessions
        partial, = (root / "capture").glob("*.smt2")
        assert sha(partial) == sha(saved[0])
        row.update(incomplete=metrics(partial))
        return row, sites, tasks
    assert row["exit"] == 0
    assert {p.name for p in spark} == {"p.spark", "main.spark"}
    assert {x.parent.name for x in sessions} == {"p__" + name.lower() for name in ranges.values()}
    assert {p.stem for p in work} == {x.parent.name for x in sessions}
    covered, checks, flow = [], {}, []
    for f in spark:
        data = load(f)
        assert data["progress"] == "PROGRESS_PROOF" and data["stop_reason"] == "STOP_REASON_NONE"
        assert not any(data[key] for key in ("skip_flow_proof","skip_proof","warn_error","pragma_assume"))
        def entity(key):
            return data["entities"][" " + str(int(key))]["name"]
        for key, status in data["spark"].items():
            assert status == "all"
            covered.append(entity(key))
        flow.extend(data["flow"])
        for item in data["proof"]:
            line = item["line"]
            assert line not in checks and item["rule"] == "VC_RANGE_CHECK"
            assert item["file"] == item["check_file"] == "p.adb"
            assert item["check_line"] == line and item["check_col"] == item["col"] == 18
            assert item["severity"] == "info" and item["how_proved"] == "prover"
            assert entity(item["entity"]) == "P." + ranges[line]
            checks[line] = item["check_tree"]
    assert checks.keys() == ranges.keys()
    term = {(line, name) for _, line, rule, name in sites if rule == "termination"} if not focus else set()
    expected = ["P." + name for name in ranges.values()] + ["P." + name for _, name in term]
    if not focus:
        expected.extend(["Main", "P"])
    assert sorted(covered) == sorted(expected)
    warnings = [item for item in flow if item["severity"] == "warning"]
    assert len(warnings) == int(row["kind"] == "state" and not focus)
    assert all((i["rule"],i["file"],i["line"],i["col"]) == ("INEFFECTIVE","main.adb",6,14)
               for i in warnings)
    assert Counter((i["line"],i["col"],i["file"],i["rule"],i["severity"]) for i in flow if i not in warnings) == Counter(
        (line,13,"p.ads","SUBPROGRAM_TERMINATION","info") for line, _ in term)
    raw, normalized, trivial = [], [], 0
    for session in sessions:
        line = next(k for k, v in ranges.items() if "p__" + v.lower() == session.parent.name)
        xml = ET.parse(session)
        provers = {p.get("id"):p.get("name") for p in xml.findall("prover")}
        assert xml.find("file").get("proved") == "true"
        split, = xml.findall(".//transf")
        assert split.get("name") == ("path_split" if row["mode"] == "paths" else "split_goal_wp_conj")
        attempts = []
        for goal in split.findall("goal"):
            assert goal.get("proved") == "true"
            group = []
            assert goal.findall("proof")
            for proof in goal.findall("proof"):
                answer = proof.find("result")
                prover = provers[proof.get("prover")]
                status = answer.get("status")
                steps = int(answer.get("steps"))
                if prover == "Trivial":
                    assert status == "valid"
                    trivial += 1
                else:
                    group.append((prover, status))
                    raw.append((line, prover, status, steps))
            if group:
                assert any(status == "valid" for _, status in group)
                attempts.append(sorted(group))
        report = []
        for leaf in checks[line]:
            assert not leaf["transformations"]
            group = []
            for prover, answer in leaf["proof_attempts"].items():
                status = {"Valid":"valid","Step limit\nexceeded":"steplimitexceeded"}[answer["result"]]
                group.append((prover, status))
                normalized.append((prover, status, answer["steps"]))
            report.append(sorted(group))
        assert sorted(attempts) == sorted(report)
        assert len(report) == (1 if row["mode"] == "paths" else 2)
    assert len(raw) == len(saved)
    update = (root / "p.adb").read_text().splitlines().index("   procedure Update (X : in out Small) is") + 1
    assert row["update"] == update
    # In these pinned sessions there is one additional Trivial leaf per
    # direct function call in Update. This is a count check, not a bijection.
    assert trivial == sum(rule == "small_actual" and line > update for _, line, rule, _ in sites)
    if row["mode"] != "direct":
        assert sorted(t["name"] for t in tasks) == [p.name for p in saved]
        recorded = []
        for task in tasks:
            line = int(re.fullmatch(r"p\.adb_(\d+)_18_range_check\d*_1\.smt2", task["name"])[1])
            status = {"unsat":"valid", "unknown":"steplimitexceeded"}[task["result"]]
            recorded.append((line, task["solver"], status, task["steps"]))
            task["line"] = line
        assert Counter(raw) == Counter(recorded)
    row.update(coverage=len(covered), checks=len(checks), termination=len(term), warnings=len(warnings),
               trivial=trivial, leaves=sum(map(len,checks.values())), attempts=len(raw),
               failures=sum(s != "valid" for _, _, s, _ in raw),
               normalized_max=max(steps for _, _, steps in normalized),
               raw_max={solver:max(steps for _, name, _, steps in raw if solver == name)
                        for solver in sorted({name for _, name, _, _ in raw})},
               raw_total={solver:sum(steps for _, name, _, steps in raw if solver == name)
                          for solver in sorted({name for _, name, _, _ in raw})})
    if tasks:
        watched = [t for t in tasks if t["line"] == target]
        row.update(max_smt=max(t["bytes"] for t in tasks), max_tokens=max(t["tokens"] for t in tasks),
                   solver_ns=sum(t["ns"] for t in tasks), max_solver_ns=max(t["ns"] for t in tasks),
                   solver_cpu_s=round(sum(t["cpu_s"] for t in tasks),6),
                   max_solver_kib=max(t["maxrss_kib"] for t in tasks),
                   target_sha256=sorted(t["sha256"] for t in watched),
                   target_smt=max(t["bytes"] for t in watched))
    return row, sites, tasks


def collect(measured, controls):
    rows, source, attempts = {}, {}, {}
    for run in sorted([*measured.glob("*/run.json"), *controls.glob("*/run.json")]):
        name = run.parent.name
        assert name not in rows
        rows[name], source[name], attempts[name] = check(run.parent)
    expected = {"base-0-whole", "base-0-direct", "state-16-whole", "state-32-direct",
                "branch-96-whole", "branch-256-whole"}
    for kind in ("unused", "block", "expr", "fan", "branch", "state"):
        expected.add(f"{kind}-8-focus")
        expected.update(f"{kind}-{n}-whole" for n in (1, 8, 32))
        if kind in ("branch", "state"):
            expected.update(f"{kind}-{n}-{mode}" for n in (2, 4) for mode in ("whole", "paths"))
        else:
            expected.add(f"{kind}-64-whole")
    assert rows.keys() == expected
    for name, row in rows.items():
        if row["mode"] == "whole" and row["source_bytes"] <= 4096:
            assert row["silver_check"] == 0 and row["stdout"] == "Accepted: silver.\n"
        if row["mode"] in ("focus", "direct", "paths"):
            other = rows[f'{row["kind"]}-{row["n"]}-whole']
            assert other["input_sha256"] == row["input_sha256"]
            if row["mode"] == "focus":
                assert row["target_sha256"] == other["target_sha256"]
            if row["mode"] == "direct":
                report = "obj/explore/measure/gnatprove"
                root = (measured if (measured / name).exists() else controls) / name
                assert sorted(sha(p) for p in (root / report).glob("*.smt2")) == other["target_sha256"]
                assert sha(root / report / "p__update/why3session.xml") == sha(
                    measured / other["label"] / report / "p__update/why3session.xml")
    projections = sorted(controls.glob("*/projection.json"))
    assert {p.parent.name for p in projections} == {f"{g}-{s}" for g in ("guarded", "unprotected")
                                                    for s in ("lower", "upper")}
    for p in projections:
        name = p.parent.name
        attempts[name] = dispatch(p.parent)
        query, = attempts[name]
        assert query["result"] == ("sat" if name == "unprotected-upper" else "unsat")
    negative = controls / "negative"
    source["negative"] = inventory(negative, False)
    attempts["negative"] = dispatch(negative)
    result = load(negative / "negative.json")
    assert result["exit"] == 1 and result["silver_check"] == 2
    report = negative / "obj/explore/measure/gnatprove"
    failed, = load(report / "p.spark")["proof"]
    assert failed["rule"] == "VC_RANGE_CHECK" and failed["line"] == 5 and failed["severity"] == "high"
    assert failed["cntexmp_value"]["inputs"] == [{"name":"X","kind":"variable","value":"9"}]
    xml = ET.parse(report / "p__update/why3session.xml")
    provers = {p.get("id"):p.get("name") for p in xml.findall("prover")}
    assert Counter((provers[p.get("prover")], int(p.find("result").get("steps"))) for p in xml.findall(".//proof")) == Counter(
        (t["solver"], t["steps"]) for t in attempts["negative"])
    return rows, source, attempts


if __name__ == "__main__":
    assert __debug__
    measured, controls, out = map(Path, sys.argv[1:])
    rows, source, attempts = collect(measured, controls)
    out.mkdir(exist_ok=True)
    for key, data in (("measurements",rows), ("sites",source), ("attempts",attempts)):
        (out / (key + ".json")).write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
    headers = ("label source_bytes silver_check exit stop checks termination warnings leaves trivial "
               "attempts failures dispatch completed_max_bytes partial_bytes max_tokens "
               "cvc5_goal_implications cvc5_context_assertions cvc5_peak_steps cvc5_total_steps "
               "z3_total_steps normalized_max saved_task_bytes solver_ns max_solver_ns max_solver_kib "
               "elapsed_s tree_rss_bytes tree_pss_bytes gnatwhy3_rss_bytes orders max_order order_bytes "
               "report_bytes retained_object_bytes").split()
    with (out / "summary.csv").open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=headers, extrasaction="ignore", lineterminator="\n")
        writer.writeheader()
        for row in sorted(rows.values(), key=lambda r:(r["kind"], r["n"], r["mode"])):
            target = [t for t in attempts[row["label"]] if t["solver"] == "CVC5" and t["line"] == row["target"]]
            writer.writerow(dict(row, completed_max_bytes=row.get("max_smt"),
                partial_bytes=row.get("incomplete", {}).get("bytes"),
                cvc5_goal_implications=target[0]["goal_implications"] if target else None,
                cvc5_context_assertions=target[0]["assertions"]-1 if target else None,
                cvc5_peak_steps=row.get("raw_max", {}).get("CVC5"),
                cvc5_total_steps=row.get("raw_total", {}).get("CVC5"),
                z3_total_steps=row.get("raw_total", {}).get("Z3")))
    print(len(rows), "GNATprove comparisons,", sum(map(len, attempts.values())), "completed observed solver invocations including controls")
