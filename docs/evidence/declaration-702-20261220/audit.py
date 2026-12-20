"""Offline consistency checks for the retained #702 Linux runs."""
from collections import Counter
from copy import deepcopy
import json
import lzma
import re
import xml.etree.ElementTree as ET

from compare import HERE, MATCH, earlier, run

ROOT = earlier.ROOT
parse = earlier.prior.parse
VALID = {"Trivial", "Z3", "CVC5", "altergo"}
GOALS = dict(bound_match=15, expected=9, model=7, pair=15, prefix_of=20, read=18,
             scan=35, skip=53, take=23, token=35, trivia=40, word=4)
EXPECTED = {"defining__" + k: v for k, v in GOALS.items()} | {
    "spelling__" + k: v for k, v in dict(fold=2, fits=2, ready=6, spells=30, matches=106).items()}


def inputs(meta):
    tools = earlier.read_pack(earlier.OLD)["matrix"][0]["tools"]
    native = HERE / "native"
    binaries = {"$LAB/build/bin/" + b for b in
                ("run_reader", "run_match", "library_reports_probe", "report_projection_probe")}
    for key, count in (("proof", 18), ("build", 179), ("test", 231), ("lean", 19)):
        row = meta[key]
        assert row["tools"] == tools and len(row["inputs"]) == count
        assert row["affinity"] == ([0, 1, 2] if key == "lean" else [4, 5, 6, 7])
        assert row["workers"] == len(row["affinity"])
        for name, value in row["inputs"].items():
            if name in binaries or name == "$LEAN" or name.startswith(("$HOST/.", "/usr/bin/")):
                continue  # Only retained as digests outside the source checkout.
            for prefix, root in (
                    ("$LAB/tree/", ROOT), ("$HOST/scripts/", ROOT / "scripts"),
                    ("$LAB/contract/", native), ("$LAB/lean/", HERE / "lean"),
                    ("$LAB/build/production/", ROOT / "src"),
                    ("$LAB/build/proof/", ROOT / "proof"), ("$LAB/build/", native)):
                if name.startswith(prefix):
                    path = root / name.removeprefix(prefix)
                    if path.parent == native / "src" and path.stem == "spelling":
                        path = MATCH / "native/src" / path.name
                    if path.parent == native / "test" and path.name != "run_reader.adb":
                        path = (MATCH / "native/test" if path.name == "run_match.adb"
                                else ROOT / "tests") / path.name
                    assert earlier.digest(path.read_bytes()) == value, name
                    break
            else:
                raise AssertionError(name)
    assert binaries == {s for s in meta["test"]["inputs"] if s.startswith("$LAB/build/")}
    for stem in ("defining", "spelling"):
        for ext in (".ads", ".adb"):
            path = "src/" + stem + ext
            assert meta["proof"]["inputs"]["$LAB/contract/" + path] == (
                meta["build"]["inputs"]["$LAB/build/" + path])


def sessions(files):
    assert set(files) == set(EXPECTED)
    outcomes = Counter()
    for name, count in EXPECTED.items():
        session = ET.fromstring(files[name])
        provers = {p.get("id"): p.get("name") for p in session.findall("prover")}
        assert [p.get("name") for p in session.findall("file/path")] == ["..", name+".gnat-json"]
        parent, = session.findall("file/theory/goal")
        split, = parent.findall("transf")
        assert parent.get("proved") == split.get("proved") == "true"
        assert split.get("name") == "split_goal_wp_conj"
        goals = split.findall("goal")
        assert [g.get("name") for g in goals] == [f"def'vc.{i}" for i in range(count)]
        for goal in goals:
            assert goal.get("proved") == "true" and not goal.findall("transf")
            valid = frozenset(provers[p.get("prover")] for p in goal.findall("proof")
                              if p.find("result").get("status") == "valid")
            assert valid and valid <= VALID
            outcomes[valid] += 1
    assert outcomes.total() == 420 and outcomes[frozenset({"Trivial"})] == 76
    return outcomes


def proof_checks(files, command):
    records, notes, branches, posts = Counter(), Counter(), Counter(), Counter()
    summary = files["gnatprove.out"]
    assert re.search(r"^Total +197 +34 \(17%\) +163 \(83%\) +\. +\.$", summary, re.M)
    for unit, count, flow, proof in (("Defining", 17, 24, 122), ("Spelling", 6, 10, 41)):
        rep = parse(files[unit.lower() + ".spark"])
        assert rep["progress"] == "PROGRESS_PROOF" and rep["stop_reason"] == "STOP_REASON_NONE"
        assert all(rep[k] == [] for k in ("pragma_assume", "skip_proof", "skip_flow_proof"))
        assert f"in unit {unit.lower()}, {count} subprograms and packages out of {count} analyzed" in summary
        names = {int(i): v["name"] for i, v in rep["entities"].items()}
        covered = {names[int(i)] for i in rep["spark"]}
        expected = {s.replace("__", ".") for s in EXPECTED if s.startswith(unit.lower()+"__")}
        if unit == "Defining":
            expected.update(("defining.allowed", "defining.finish", "defining.part", "defining.space"))
        assert {n.lower() for n in covered} == expected | {unit.lower()}
        assert rep["spark"] == dict.fromkeys(rep["spark"], "all") and len(rep["spark"]) == count
        for note in rep["warn_error"]:
            assert note["severity"] == "warning" and note["how_proved"] == "trivial"
            notes[note["rule"], note["file"], note["line"], note["col"]] += 1
        for key, how, total in (("flow", "flow", flow), ("proof", "prover", proof)):
            assert len(rep[key]) == total
            for r in rep[key]:
                assert r["severity"] == "info" and r["how_proved"] == how
                assert not {"justification", "justified", "suppressed", "annot_kind", "justif_msg"} & r.keys()
                owner = names[r["entity"]]
                assert owner in covered
                records[r["rule"], owner, r["file"], r["line"], r["col"]] += 1
                if r["rule"] == "VC_POSTCONDITION":
                    posts[owner] += 1
                if key == "proof":
                    assert r["check_tree"]
                    for branch in r["check_tree"]:
                        assert not branch["transformations"]
                        valid = frozenset(k for k, a in branch["proof_attempts"].items()
                                          if a["result"] == "Valid")
                        assert valid and valid <= VALID
                        branches[valid] += 1
    assert posts == Counter(["Defining."+n for n in
        ("Word", "Trivia", "Take", "Prefix_Of", "Read", "Bound_Match", "Skip", "Scan")]
        + ["Spelling.Matches"])
    assert notes == Counter((rule, "defining.ads", line, 13) for line in (30, 74)
                            for rule in ("numeric-variant", "contracts-recursive"))
    assert branches.total() == 348
    assert sessions(files["sessions"]) == branches + Counter({frozenset({"Trivial"}): 72})
    sarif, = parse(files["gnatprove.sarif"])["runs"]
    invocation, = sarif["invocations"]
    assert invocation["executionSuccessful"] and invocation["exitCode"] == 0
    assert invocation["commandLine"].split() == command[command.index("gnatprove"):]
    actual, advisories = Counter(), Counter()
    for result in sarif["results"]:
        loc, = result["locations"]
        site = loc["physicalLocation"]
        region = site["region"]
        pos = site["artifactLocation"]["uri"], region["startLine"], region["startColumn"]
        if result["kind"] == "open":
            assert result["level"] == "warning"
            advisories[result["ruleId"], *pos] += 1
        else:
            assert result["kind"] == "pass" and result["level"] == "none"
            assert not result.get("suppressions")
            entity, = loc["logicalLocations"]
            actual[result["ruleId"], entity["name"], *pos] += 1
    assert records == actual and notes == advisories


def main():
    packet = parse(lzma.decompress((HERE / "records.json.xz").read_bytes()))
    meta = packet["journals"]
    inputs(meta)
    command = meta["proof"]["command"]
    proof_checks(packet["proof"], command)
    damaged = deepcopy(packet["proof"])
    rep = parse(damaged["defining.spark"])
    post, = (r for r in rep["proof"] if r["rule"] == "VC_POSTCONDITION" and r["line"] == 130)
    post["check_tree"][0]["proof_attempts"].clear()
    damaged["defining.spark"] = json.dumps(rep)
    try:
        proof_checks(damaged, command)
    except AssertionError:
        pass
    else:
        raise AssertionError("Missing report composition proof was accepted")
    print("197 native checks, 348 branches, 420 Why3 leaves. Rejected a lost Bound_Match result.")
    receipt = packet["lean"]
    assert receipt == (HERE / "lean/receipt.txt").read_text()
    for name, value in meta["lean"]["inputs"].items():
        if name.endswith((".lean", "lean-toolchain", "replay.py")) or name == "$LEAN":
            short = "lean" if name == "$LEAN" else name.rsplit("/", 1)[-1]
            assert value + " " + short in receipt.splitlines()
    assert "Silver axiom audit passed" in receipt and "Silver.Defining.bound_iff_raw" in receipt
    print("Lean inputs and audit receipt agree.")
    results = packet["tests"]
    assert results == parse((HERE / "results.json").read_bytes())
    assert run() == {"cases": results["cases"],
                     "decoys_matching_spelling_only": results["decoys_matching_spelling_only"]}
    assert results["calls"] == dict(run_reader=49, library_reports_probe=3,
                                    report_projection_probe=6, run_match=3)
    print("Six real report pairs and all 49 expected reader outcomes agree with the Linux record.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
