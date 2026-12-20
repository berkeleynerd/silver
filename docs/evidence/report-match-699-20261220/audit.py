"""Offline replay of the archived SPARK proof, inputs, and expected comparisons."""
from collections import Counter
from copy import deepcopy
import json
import lzma
import re
import xml.etree.ElementTree as ET

from exercise import (HERE, ROOT, OLD, prior, digest, folded_model, expected_projection,
                      read_pack, run)


def input_checks(meta):
    native = HERE / "native"
    tools = read_pack(OLD)["matrix"][0]["tools"]
    for key, n in (("final",16), ("build",176), ("test3",212), ("lean-lab/bridge",18)):
        item = meta[key]
        assert item["tools"] == tools and len(item["inputs"]) == n
        for name, value in item["inputs"].items():
            for prefix, root in (
                    ("$LAB/tree/", ROOT), ("$HOST/scripts/", ROOT / "scripts"),
                    ("$LAB/final/", native), ("$LAB/lean/", HERE / "lean"),
                    ("$LAB/exercise/production/", ROOT / "src"),
                    ("$LAB/exercise/proof/", ROOT / "proof"),
                    ("$LAB/exercise/test/", ROOT / "tests"),
                    ("$LAB/exercise/", native)):
                if name.startswith("$LAB/exercise/bin/"):
                    break
                if name.startswith(prefix):
                    path = root / name.removeprefix(prefix)
                    if path.name == "run_match.adb":
                        path = native / "test/run_match.adb"
                    assert digest(path.read_bytes()) == value, name
                    break
    for path in ("src/spelling.ads", "src/spelling.adb"):
        assert meta["final"]["inputs"]["$LAB/final/"+path] == (
            meta["build"]["inputs"]["$LAB/exercise/"+path])
    assert set(k for k in meta["test3"]["inputs"] if k.startswith("$LAB/exercise/")) == {
        "$LAB/exercise/bin/" + k for k in ("library_reports_probe","report_projection_probe","run_match")}


def sessions(files):
    expected = {"fold":2, "fits":2, "ready":6, "spells":30, "matches":106}
    assert set(files) == {"spelling__"+name for name in expected}
    trivial = 0
    for short, count in expected.items():
        name = "spelling__" + short
        session = ET.fromstring(files[name])
        provers = {p.get("id"):p.get("name") for p in session.findall("prover")}
        assert [p.get("name") for p in session.findall("file/path")] == ["..", name+".gnat-json"]
        split, = session.findall("file/theory/goal/transf")
        assert split.get("proved") == "true" and split.get("name") == "split_goal_wp_conj"
        goals = split.findall("goal")
        assert [g.get("name") for g in goals] == [f"def'vc.{i}" for i in range(count)]
        for goal in goals:
            assert goal.get("proved") == "true" and not goal.findall("transf")
            valid = {provers[p.get("prover")] for p in goal.findall("proof")
                     if p.find("result").get("status") == "valid"}
            assert valid and valid <= {"Trivial", "Z3", "CVC5", "altergo"}
            trivial += valid == {"Trivial"}
    assert trivial == 33


def proof_checks(files, command):
    report = prior.parse(files["spelling.spark"])
    assert report["progress"] == "PROGRESS_PROOF" and report["stop_reason"] == "STOP_REASON_NONE"
    assert all(report[k] == [] for k in ("pragma_assume", "skip_proof", "skip_flow_proof", "warn_error"))
    units = {int(k):v["name"] for k,v in report["entities"].items()}
    assert len(units) == 6 and set(units.values()) == {"Spelling", "Spelling.Fits", "Spelling.Fold",
        "Spelling.Ready", "Spelling.Spells", "Spelling.Matches"}
    assert report["spark"] == dict.fromkeys(report["entities"], "all")
    summary = files["gnatprove.out"]
    assert "6 subprograms and packages out of 6 analyzed" in summary
    assert re.search(r"^Total +51 +10 \(20%\) +41 \(80%\) +\. +\.$", summary, re.M)
    assert Counter(r["rule"] for r in report["flow"]) == {"GLOBAL_WRONG":5, "SUBPROGRAM_TERMINATION":5}
    assert Counter(r["rule"] for r in report["proof"]) == {
        "VC_OVERFLOW_CHECK":18, "VC_INDEX_CHECK":12, "VC_RANGE_CHECK":5,
        "VC_LOOP_INVARIANT_INIT":2, "VC_LOOP_INVARIANT_PRESERV":2,
        "VC_PRECONDITION":1, "VC_POSTCONDITION":1}
    records = Counter()
    leaves = 0
    for group, how in (("flow","flow"), ("proof","prover")):
        for row in report[group]:
            assert row["severity"] == "info" and row["how_proved"] == how
            assert "justification" not in row and not row.get("suppressed")
            key = (row["rule"], units[row["entity"]], row["file"], row["line"], row["col"])
            records[key] += 1
            if group == "proof":
                assert row["check_tree"]
                for branch in row["check_tree"]:
                    assert not branch["transformations"]
                    assert any(t["result"] == "Valid" for t in branch["proof_attempts"].values())
                    leaves += 1
    assert records[("VC_POSTCONDITION", "Spelling.Matches", "spelling.ads", 54, 27)] == 1
    assert leaves == 113
    sarif, = prior.parse(files["gnatprove.sarif"])["runs"]
    invocation, = sarif["invocations"]
    assert invocation["executionSuccessful"] and invocation["exitCode"] == 0
    assert invocation["commandLine"].split() == command[command.index("gnatprove"):]
    actual = Counter()
    for result in sarif["results"]:
        assert result["kind"] == "pass" and result["level"] == "none"
        loc, = result["locations"]
        entity, = loc["logicalLocations"]
        site = loc["physicalLocation"]
        region = site["region"]
        actual[result["ruleId"],entity["name"],site["artifactLocation"]["uri"],
               region["startLine"],region["startColumn"]] += 1
    assert actual == records


class Model:
    """Repeat the harness using software expectations, without running Ada."""
    def __init__(self):
        self.calls = Counter()

    def match(self, *args):
        self.calls["run_match"] += 1
        return folded_model(*args)

    def project(self, raw):
        self.calls["report_projection_probe"] += 1
        if not prior.parse(raw)["proof"]:
            return raw
        return expected_projection(raw)

    def policy(self, src, text):
        self.calls["library_reports_probe"] += 1
        # Only the expected outcomes on this closed fixture set. This is
        # neither a general report policy nor a new native observation.
        report = prior.parse(text)
        return (report["entities"][" 1"]["name"] == "Main.Update"
                and report["spark"].get(" 1") == "all")


def main():
    packet = prior.parse(lzma.decompress((HERE / "records.json.xz").read_bytes()))
    meta = packet["journals"]
    input_checks(meta)
    command = meta["final"]["command"]
    proof_checks(packet["proof"], command)
    sessions(packet["proof"]["sessions"])
    damaged = deepcopy(packet["proof"])
    data = prior.parse(damaged["spelling.spark"])
    post, = (r for r in data["proof"] if r["rule"] == "VC_POSTCONDITION")
    post["check_tree"][0]["proof_attempts"].clear()
    damaged["spelling.spark"] = json.dumps(data)
    try:
        proof_checks(damaged, command)
    except AssertionError:
        pass
    else:
        raise AssertionError("undischarged postcondition branch")
    print("SPARK: 10 flow, 41 proof, 113 valid branches, 146 Why3 goals. Rejected a lost postcondition result.")
    text = packet["lean"]
    assert text == (HERE / "lean/receipt.txt").read_text()
    for filename in ("ReportMatch.lean","replay.py"):
        assert meta["lean-lab/bridge"]["inputs"]["$LAB/lean/"+filename] + " " + filename in text
    assert meta["lean-lab/bridge"]["inputs"]["$LEAN"] + " lean" in text
    assert "Silver axiom audit passed: 107 declarations" in text and "Checked 18 named theorems" in text
    print("Lean receipt and inputs match.")
    results = packet["tests"]
    assert results == prior.parse((HERE / "results.json").read_bytes())
    assert json.loads(json.dumps(run(Model()))) == results
    print("All six original pairs and expected comparisons match the recorded Linux results.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
