"""Verify the retained #705 Linux record without invoking the toolchain."""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
import lzma
import re
import xml.etree.ElementTree as ET

from compare import HERE, exercise

ROOT = HERE.parents[2]
PROBE = "silver_output_profile.adb"
UNIT = "Silver_Output_Profile.Check_Export"
VALID = {"Trivial", "Z3"}


def parse(data):
    def unique(items):
        assert len(dict(items)) == len(items)
        return dict(items)
    return json.loads(data, object_pairs_hook=unique)


def source_bytes(name):
    for prefix, folder in (
        ("$LAB/tree/", ROOT), ("$HOST/scripts/", ROOT / "scripts"),
        ("$LAB/lean/", HERE / "lean"), ("$LAB/entry/", HERE / "lean"),
        ("$LAB/build/test/defining", HERE.parent / "declaration-702-20261220/native/src"),
        ("$LAB/build/test/spelling", HERE.parent / "report-match-699-20261220/native/src"),
        ("$LAB/build/test/", HERE / "native"),
    ):
        if name.startswith(prefix):
            return (folder / (name.split("/")[-1] if prefix[-1] != "/"
                              else name.removeprefix(prefix))).read_bytes()
    for stage in ("export", "build"):
        prefix = f"$LAB/{stage}/"
        if name.startswith(prefix):
            rel = name.removeprefix(prefix)
            if rel.startswith(("src/", "proof/")):
                data = (ROOT / rel).read_bytes()
                if stage == "export" and rel == "src/" + PROBE:
                    ending = b"end Silver_Output_Profile;\n"
                    assert data.endswith(ending)
                    data = data.removesuffix(ending) + (HERE / "native/export.inc").read_bytes() + ending
                return data
            assert rel in ("probe.gpr", "harness.gpr")
            return (HERE / "native" / rel).read_bytes()
    raise AssertionError(name)


def inputs(meta):
    assert set(meta) == {"build", "test", "proof", "lean"}
    for key, row in meta.items():
        assert row["affinity"] == [4, 5, 6, 7]
        assert row["workers"] == len(row["affinity"])
        assert row["tools"] == meta["build"]["tools"]
        for name, value in row["inputs"].items():
            if name in ("$LEAN", "$LAB/build/bin/read_table") or name.startswith(
                    ("$HOST/.", "/usr/bin/", "$CACHE/")):
                continue  # External files retained as hashes.
            assert sha256(source_bytes(name)).hexdigest() == value, name
    for key, count in (("proof", 173), ("build", 176), ("test", 17)):
        assert len(meta[key]["inputs"]) == count
    for key, stage in (("proof", "export"), ("build", "build")):
        files = meta[key]["inputs"]
        assert all(f"$LAB/{stage}/src/{p.name}" in files for p in (ROOT / "src").iterdir() if p.is_file())
    assert "$LAB/build/bin/read_table" in meta["test"]["inputs"]


def proof_checks(files, command):
    rep = parse(files["silver_output_profile.spark"])
    assert rep["progress"] == "PROGRESS_PROOF" and rep["stop_reason"] == "STOP_REASON_NONE"
    assert all(rep[k] == [] for k in ("pragma_assume", "skip_proof", "skip_flow_proof"))
    assert rep["spark"] == {" 1": "all"} and rep["entities"][" 1"]["name"] == UNIT
    assert re.search(r"^Total +2 +1 \(50%\) +1 \(50%\) +\. +\.$", files["gnatprove.out"], re.M)
    notes, records, branches = Counter(), Counter(), Counter()
    for note in rep["warn_error"]:
        assert note["severity"] == "warning" and note["how_proved"] == "trivial"
        notes[note["rule"], note["file"], note["line"], note["col"]] += 1
    assert Counter(k[0] for k in notes.elements()) == {"contracts-recursive": 81, "numeric-variant": 50}
    for key, how, rule, line, col in (("flow", "flow", "GLOBAL_WRONG", 12019, 28),
                                      ("proof", "prover", "VC_POSTCONDITION", 12021, 10)):
        r, = rep[key]
        assert r["severity"] == "info" and r["how_proved"] == how and r["entity"] == 1
        assert (r["rule"], r["file"], r["line"], r["col"]) == (rule, PROBE, line, col)
        assert not {"justification", "justified", "suppressed", "annot_kind", "justif_msg"} & r.keys()
        records[rule, UNIT, PROBE, line, col] += 1
        if key == "proof":
            for branch in r["check_tree"]:
                assert not branch["transformations"]
                valid, = [k for k, a in branch["proof_attempts"].items() if a["result"] == "Valid"]
                assert valid in VALID
                branches[valid] += 1
    assert branches == {"Trivial": 2, "Z3": 7}
    name, = files["sessions"]
    assert name == "silver_output_profile__check_export"
    session = ET.fromstring(files["sessions"][name])
    provers = {p.get("id"): p.get("name") for p in session.findall("prover")}
    assert [p.get("name") for p in session.findall("file/path")] == ["..", name + ".gnat-json"]
    source, = session.findall("file")
    theory, = source.findall("theory")
    assert source.get("proved") == theory.get("proved") == "true"
    parent, = session.findall("file/theory/goal")
    split, = parent.findall("transf")
    assert parent.get("proved") == split.get("proved") == "true"
    assert split.get("name") == "split_goal_wp_conj"
    goals = split.findall("goal")
    assert [g.get("name") for g in goals] == [f"def'vc.{i}" for i in range(24)]
    outcomes = Counter()
    for goal in goals:
        assert goal.get("proved") == "true" and not goal.findall("transf")
        valid, = [provers[p.get("prover")] for p in goal.findall("proof")
                  if p.find("result").get("status") == "valid"]
        outcomes[valid] += 1
    assert outcomes == branches + Counter(Trivial=15)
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
    rep = parse(damaged["silver_output_profile.spark"])
    rep["proof"][0]["check_tree"].pop()
    damaged["silver_output_profile.spark"] = json.dumps(rep)
    try:
        proof_checks(damaged, command)
    except AssertionError:
        pass
    else:
        raise AssertionError("Missing postcondition branch accepted")
    for level in ("file", "file/theory"):
        damaged = deepcopy(packet["proof"])
        name, = damaged["sessions"]
        tree = ET.fromstring(damaged["sessions"][name])
        tree.find(level).set("proved", "false")
        damaged["sessions"][name] = ET.tostring(tree, encoding="unicode")
        try:
            proof_checks(damaged, command)
        except AssertionError:
            continue
        raise AssertionError("Accepted unproved " + level)
    print("2 focused checks, 9 branches, 24 Why3 leaves. Detected missing branch and failed aggregates.")
    results = packet["tests"]
    assert results == exercise() and results["admitted"] == 275 and results["distinct"] == 616
    print("All 616 reconstructed inputs and expected outputs match the original transcript.")
    receipt = packet["lean"]
    assert receipt == (HERE / "lean/receipt.txt").read_text()
    for name, value in meta["lean"]["inputs"].items():
        if name == "$LAB/tree/proof/Silver/ScalarWorkerSingleEndpoint.lean":
            # Existing source checked in inputs(). The replay imports this module.
            assert "SILVER_MODULE Silver.ScalarWorkerSingleEndpoint" in receipt.splitlines()
            continue
        if name.endswith((".lean", "lean-toolchain", "replay.py")) or name == "$LEAN":
            short = "lean" if name == "$LEAN" else name.rsplit("/", 1)[-1]
            assert value + " " + short in receipt.splitlines()
    assert "Silver axiom audit passed" in receipt
    assert "foundations: [propext, Classical.choice, Quot.sound]" in receipt
    for p in (HERE / "lean").glob("*.lean"):
        assert sha256(p.read_bytes()).hexdigest() + " " + p.name in receipt.splitlines()
    for module in ("Entry", "PublicTable", "Gaps", "LayoutLexical", "NameSlots",
                   "Installation", "Defining", "ReportMatch", "Small", "Dispatch", "Walk", "Bridge"):
        assert "SILVER_MODULE Silver." + module in receipt.splitlines()
    print("Lean inputs and audit receipt agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
