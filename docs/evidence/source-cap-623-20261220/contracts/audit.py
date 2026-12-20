"""Source census and independent checks for these exact Ada/SPARK templates."""
from collections import Counter
from copy import deepcopy
import hashlib
import json
import lzma
from pathlib import Path
import re
import sys
from xml.etree import ElementTree as ET

import frontier
import probe


def facts(source):
    """Derive intervals and sites from the original files, before reading reports."""
    body, spec = source["rewards.adb"], source["rewards.ads"]
    limits = {name: (int(lo), int(hi)) for name, lo, hi in re.findall(
        r"subtype (\w+) is Integer range (\d+) \.\. (\d+);", spec)}
    assert limits["Points"] == (0, 99)
    assert spec.splitlines()[4].index("Show") + 1 == 13
    flow = [("Show", "rewards.ads", 5, 13, "SUBPROGRAM_TERMINATION")]
    checks, edges, ranges, branches = [], {}, {}, {}
    bad = []
    lines = body.splitlines()
    for number, line in enumerate(lines, 1):
        if line.strip().startswith("function "):
            owner, result = re.fullmatch(
                r" +function (\w+) \(Place, X : Integer\) return (\w+) is", line).groups()
            if owner != "Show":
                flow.append((owner, "rewards.adb", number, line.index(owner)+1, "SUBPROGRAM_TERMINATION"))
                ranges[owner] = [0]  # the default return
                branches[owner] = []
        if line.strip().startswith("Value : "):
            flow.append(("Show", "rewards.adb", number, line.index("Value")+1, "UNINITIALIZED"))
        if ":= Pick_" in line:
            lo, hi, callee = re.fullmatch(
                r" +when (\d+) \.\. (\d+) => Value := (Pick_\d+) \(Place, X\);", line).groups()
            assert callee not in edges and branches[callee] == list(range(int(lo), int(hi)+1))
            edges[callee] = f"{number}s{line.index(callee)+1}"
        if "return X +" in line:
            place, upper = map(int, re.fullmatch(
                r" +if Place = (\d+) and then X in 0 \.\. (\d+) then", lines[number-2]).groups())
            delta = int(re.fullmatch(r" +return X \+ (\d+);", line)[1])
            branches[owner].append(place)
            ranges[owner].extend([delta, upper + delta])
            assert 0 <= delta <= upper + delta < 2**31
            site = (owner, "rewards.adb", number, line.index("+")+1)
            checks.append((*site, "VC_OVERFLOW_CHECK"))
            if result == "Points":
                checks.append((*site, "VC_RANGE_CHECK"))
                if upper + delta > limits[result][1]:
                    bad.append((place, upper, upper + delta))
        if "return Value +" in line:
            site = ("Show", "rewards.adb", number, line.index("+")+1)
            if "Value : Integer" in body:
                checks.extend([(*site, "VC_OVERFLOW_CHECK"), (*site, "VC_RANGE_CHECK")])
            elif limits["Display"] == (1, 99):
                assert "if Value = 99 then" in body
                checks.append((*site, "VC_RANGE_CHECK"))
    assert set(edges) == set(ranges)
    assert sorted(i for b in branches.values() for i in b) == list(range(1, 13))
    assert body.count("return 0;") == len(edges)
    return flow, checks, edges, bad, {k: [min(v), max(v)] for k, v in ranges.items()}


def verify_sites(expected, actual):
    missing = Counter(expected) - Counter(actual)
    excess = Counter(actual) - Counter(expected)
    if missing or excess:
        raise ValueError(f"missing {list(missing.elements())}, extra {list(excess.elements())}")


def claims(report):
    def key(c):
        return (report["entities"][f" {c['arg']}"]["name"], c["predicate"])
    return [(key(r["claim"]), sorted(map(key, r["assumptions"]))) for r in report["assumptions"]]


def entities(report):
    assert not any(report.get(key) for key in ("pragma_assume", "skip_flow_proof", "skip_proof"))
    assert report["progress"] == "PROGRESS_PROOF" and report["stop_reason"] == "STOP_REASON_NONE"
    assert all(value == "all" for value in report["spark"].values())
    return [report["entities"][i]["name"] for i in report["spark"]]


def census(data, source):
    flow, checks, edges, bad, intervals = facts(source)
    pkg, main = data["reports"]["rewards.spark"], data["reports"]["main.spark"]
    helpers = {"Rewards." + k for k in edges}
    verify_sites(["Rewards", "Rewards.Show", *helpers], entities(pkg))
    assert entities(main) == ["Main"] and not main["flow"] and not main["proof"]
    assert claims(main) == [(("Main", "CLAIM_EFFECTS"), [("Rewards.Show", "CLAIM_EFFECTS")])]
    expected = [((name, "CLAIM_AORTE"), []) for name in ["Rewards", *helpers]]
    expected.append((("Rewards.Show", "CLAIM_AORTE"), sorted(
        (h, kind) for h in helpers for kind in ("CLAIM_AORTE", "CLAIM_EFFECTS"))))
    # The two negative templates leave exactly one owner without a claim.
    if bad or "Value : Integer;" in source["rewards.adb"]:
        failed = "Rewards.Pick_0" if bad else "Rewards.Show"
        expected = [row for row in expected if row[0][0] != failed]
    assert sorted(claims(pkg)) == sorted(expected)

    def site(r):
        n = pkg["entities"][f" {r['entity']}"]["name"]
        assert n.startswith("Rewards.")
        return n.split(".")[1], r["file"], r["line"], r["col"], r["rule"]

    verify_sites(flow, list(map(site, pkg["flow"])))
    verify_sites(checks, list(map(site, pkg["proof"])))
    labels = []
    for filename, order in data["orders"].items():
        owner = filename.split("__")[1].split(".")[0]
        labels.extend((owner, file, int(line), int(col), rule)
                      for rule, file, line, col in re.findall(
                          r"(VC_[A-Z_]+):(rewards.adb):(\d+):(\d+)", order))
    verify_sites([(k.lower(), *rest) for k, *rest in checks], labels)
    for stage in ("proof", "build"):
        if stage == "build" and data["run"]["proof"]["exit"]:
            assert not data[stage]
            continue
        ali = data[stage]
        assert re.search(r"^5V13\*Show\{.*\} 1\|5s15$", ali["main.ali"], re.M)
        for name, position in edges.items():
            lines = [s for s in ali["rewards.ali"].splitlines() if f" {name}{{" in s]
            assert len(lines) == 1 and lines[0].split()[-1] == position
    return bad, intervals, [(site(r), r["message"]["text"]) for r in pkg["flow"] + pkg["proof"]
                            if r["severity"] != "info"]


def dispatches(data):
    pkg = data["reports"]["rewards.spark"]
    expected, owners, steps = [], {}, {}
    for r in pkg["proof"]:
        assert r["how_proved"] == "prover" and len(r["check_tree"]) == 2
        for child in r["check_tree"]:
            assert not child["transformations"]
            assert child["proof_attempts"]["CVC5"]["result"] == "Valid"
        for suffix in ("", "2"):
            name = f"rewards.adb_{r['line']}_{r['col']}_{r['rule'][3:].lower()}{suffix}_1.smt2"
            expected.append(name)
            owners[name] = pkg["entities"][f" {r['entity']}"]["name"].lower().replace(".", "__")
    verify_sites(expected, [r["argv"][-1] for r in data["dispatches"]])
    steps_for_helpers = [name for name in data["sessions"] if name.startswith("rewards__pick_")]
    for owner, xml in data["sessions"].items():
        session = ET.fromstring(xml)
        prover = {x.get("id"): x.get("name") for x in session.findall("prover")}
        answers = [(prover[x.get("prover")], x.find("result")) for x in session.findall(".//proof")]
        assert all(p in ("CVC5", "Trivial") and r.get("status") == "valid" for p, r in answers)
        results = [r for p, r in answers if p == "CVC5"]
        trivial = len(answers) - len(results)
        assert trivial == (len(steps_for_helpers) if owner == "rewards__show" else 0)
        steps[owner] = [int(r.get("steps")) for r in results]
    assert Counter(owners.values()) == Counter({k: len(v) for k, v in steps.items()})
    summary = {}
    for role in ("pick", "show"):
        tasks = [r for r in data["dispatches"] if "__"+role in owners[r["argv"][-1]]]
        raw = [n for k, values in steps.items() if "__"+role in k for n in values]
        for task in tasks:
            assert task["solver"] == "cvc5" and task["exit"] == 0
            assert task["text"].count("(check-sat)") == 1
        sizes = [len(t["text"].encode()) for t in tasks]
        summary[role] = dict(tasks=len(tasks), bytes=sum(sizes), max_bytes=max(sizes, default=0),
                             steps=sum(raw), max_steps=max(raw, default=0),
                             max_kib=max((t["maxrss_kib"] for t in tasks), default=0),
                             solver_ms=round(sum(t["ns"] for t in tasks)/1e6, 2))
    return summary


def audit(rows):
    result = {}
    for key, data in rows.items():
        family, case = key.split("/")
        if case in ("consume", "sentinel"):
            assert data["source"][case + ".adb"] == (frontier.SENTINEL if case == "sentinel" else frontier.CURSOR)
            d = data["reports"][case + ".spark"]
            assert entities(d) == [case.title()]
            problems = [(r["line"], r["col"], r["rule"]) for r in d["flow"] + d["proof"]
                        if r["severity"] != "info"]
            assert problems == ([(5, 20, "VC_OVERFLOW_CHECK")] if case == "sentinel" else [])
            assert data["run"]["exit"] == int(bool(problems))
            result[key] = dict(**data["run"], flow=len(d["flow"]), proof=len(d["proof"]), open=problems)
            continue
        source = (frontier.guarded if family == "frontier" else probe.sources)(case)
        assert source == data["source"] and data["project"] == probe.GPR
        assert {k: hashlib.sha256(v.encode()).hexdigest() for k, v in source.items()} == data["run"]["input_sha256"]
        bad, intervals, issues = census(data, source)
        assert bad == ([(1, 98, 100)] if case == "bad" else [])
        failures = [site for site, _ in issues]
        required = {"bad": [("Pick_0", "rewards.adb", 6, 19, "VC_RANGE_CHECK")],
                    "wide": [("Show", "rewards.adb", 65, 20, "VC_"+k+"_CHECK") for k in ("RANGE", "OVERFLOW")]}
        verify_sites(required.get(case, []), failures)
        run = data["run"]
        assert run["proof"]["exit"] == int(bool(failures))
        if not failures:
            assert run["build"]["exit"] == run["execution"]["exit"] == 0
        result[key] = dict(source_bytes=sum(map(len, source.values())), proof=run["proof"],
                           derived=intervals, open=issues,
                           costs=None if failures else dispatches(data))
    controls = {}
    for change in ("omit", "duplicate"):
        modified = deepcopy(rows["frontier/four"])
        checks = modified["reports"]["rewards.spark"]["proof"]
        index = next(i for i, r in enumerate(checks) if r["line"] == 68)
        if change == "omit":
            checks.pop(index)
        else:
            checks[index] = next(r for r in checks if r["line"] == 6 and r["rule"] == "VC_RANGE_CHECK")
        try:
            census(modified, modified["source"])
        except ValueError as e:
            controls[change] = str(e)
            assert "Show" in str(e) and "68, 20" in str(e)
            assert ("Pick_0" in str(e)) == (change == "duplicate")
        else:
            raise AssertionError(change)
    result["controls"] = controls
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    casefile = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("cases.json.xz")
    print(json.dumps(audit(json.loads(lzma.decompress(casefile.read_bytes()))), indent=2))
