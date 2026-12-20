"""Verify the retained private reader comparisons and focused proof scope."""
from collections import Counter
import json
import lzma
from pathlib import Path
import re
from shutil import copyfile
import tempfile
import xml.etree.ElementTree as ET

from collect import digest
from compare import HERE, exercise
from refine import refine
from variant.prepare import prepare

ROOT = HERE.parents[2]
PROBE = HERE.parent / "public-table-705-20261220/native/probe.gpr"
RUNS = {"variant-lab/control":55, "variant-lab/build2":55, "initial-bin":56,
        "refined-bin":56, "proof1":49, "refined":50, "caller":50, "test":23}


def parse(text):
    def unique(pairs):
        assert len(dict(pairs)) == len(pairs)
        return dict(pairs)
    return json.loads(text, object_pairs_hook=unique)


def check_inputs(runs, tmp):
    assert runs.keys() == RUNS.keys()
    for group,key_count in RUNS.items():
        rec = runs[group]
        assert rec["outcome"] == ("failure" if group == "proof1" else "success")
        assert len(rec["inputs"]) == key_count
        cpu = [0,1,2] if group.startswith("variant") else (
            [3] if group.endswith("bin") or group == "test" else [4,5,6,7])
        assert rec["workers"] == len(cpu) and rec["affinity"] == cpu
        assert rec["tools"] == runs["refined"]["tools"]
        if group != "test":
            path = tmp / group.replace("build2", "positions2")
            path.parent.mkdir(exist_ok=True)
            prepare(ROOT, path, group.endswith("control"))
            if group in ("refined", "caller", "refined-bin"):
                refine(path / "src")
            copyfile(PROBE, path / "probe.gpr")
            copyfile(HERE / "literals.adb", path / "test/literals.adb")
            for f in (path / "src").iterdir():
                assert "$LAB/" + str(f.relative_to(tmp)) in rec["inputs"]
        for name, value in rec["inputs"].items():
            if name.startswith(("$HOST/.", "/usr/bin/")) or "/bin/" in name:
                continue  # External binaries, installed settings and test executables.
            for prefix, directory in [("$HOST/scripts/", ROOT / "scripts"),
                                      ("$LAB/variant/", HERE / "variant"),
                                      ("$LAB/tree/", ROOT), ("$LAB/", tmp)]:
                if name.startswith(prefix):
                    assert digest(directory / name[len(prefix):]) == value, name
                    break
            else:
                raise AssertionError(name)
    executables = [s for s in runs["test"]["command"] if "/bin/" in s and s.startswith("$LAB/")]
    assert len(executables) == 5 and all(s in runs["test"]["inputs"] for s in executables)


def sessions(data, failed):
    leaves = 0
    missing = []
    for name, xml in data.items():
        tree = ET.fromstring(xml)
        file, = tree.findall("file")
        assert [x.get("name") for x in file.findall("path")] == ["..", name+".gnat-json"]
        provers = {p.get("id"):p.get("name") for p in tree.findall("prover")}
        assert set(provers.values()) <= {"Trivial", "Z3", "altergo", "CVC5", "CVC5_CE"}
        provers = {k:v for k,v in provers.items() if v != "CVC5_CE"}
        theory, = file.findall("theory")
        root, = theory.findall("goal")

        def visit(goal):
            nonlocal leaves
            children = goal.findall("transf")
            if children:
                step, = children
                subgoals = step.findall("goal")
                assert subgoals and [g.get("name") for g in subgoals] == [
                    goal.get("name") + "." + str(i) for i in range(len(subgoals))]
                solved = all([visit(g) for g in subgoals])
                assert (step.get("proved") == "true") == solved
            else:
                leaves += 1
                solved = any(p.get("prover") in provers and p.find("result").get("status") == "valid"
                             for p in goal.findall("proof"))
                if not solved:
                    missing.append((name, goal.get("name")))
            assert (goal.get("proved") == "true") == solved
            return solved

        ok = visit(root)
        assert (file.get("proved") == "true") == (theory.get("proved") == "true") == ok
    assert sorted(missing) == ([("silver_output_lexical__literal_length", f"def'vc.{k}.0")
                                for k in (19, 30)] if failed else [])
    return leaves


def reports(files, cmd, failed=False):
    records, warnings = Counter(), Counter()
    entities, issues = set(), []
    flow = proof = branches = 0
    for name, data in files.items():
        if not name.endswith(".spark"):
            continue
        doc = parse(data)
        assert doc["progress"] == "PROGRESS_PROOF" and doc["stop_reason"] == "STOP_REASON_NONE"
        assert all(not doc[k] for k in ("pragma_assume", "skip_proof", "skip_flow_proof"))
        assert set(doc["spark"].values()) == {"all"}
        names = {int(k):doc["entities"][k]["name"] for k in doc["spark"]}
        entities.update(names.values())
        for r in doc["warn_error"]:
            assert r["severity"] == "warning" and r["rule"] in ("contracts-recursive","numeric-variant")
            warnings[r["rule"], r["file"], r["line"], r["col"]] += 1
        flow += len(doc["flow"])
        proof += len(doc["proof"])
        for kind in ("flow","proof"):
            for r in doc[kind]:
                site = (r["rule"], names[r["entity"]], r["file"], r["line"], r["col"])
                assert not {"justification","justified","suppressed","annot_kind","justif_msg"} & r.keys()
                assert r["how_proved"] == ("flow" if kind == "flow" else "prover")
                ok = True
                if kind == "proof":
                    assert r["check_tree"]
                    for b in r["check_tree"]:
                        branches += 1
                        valid = any(k in ("Trivial","CVC5","Z3","altergo") and v["result"] == "Valid"
                                    for k,v in b["proof_attempts"].items())
                        if not valid or b["transformations"]:
                            assert failed and not valid
                            ok = False
                assert r["severity"] == ("info" if ok else "medium")
                records["pass" if ok else "open", *site] += 1
                if not ok:
                    issues.append(site)
    assert sorted(issues) == ([("VC_RANGE_CHECK","Silver_Output_Lexical.Literal_Length",
                               "silver_output_lexical.ads", l, c) for l,c in [(334,17),(336,14)]]
                              if failed else [])
    sarif, = parse(files["gnatprove.sarif"])["runs"]
    inv, = sarif["invocations"]
    assert inv["executionSuccessful"] and inv["exitCode"] == (42 if failed else 0)
    assert inv["commandLine"].split() == cmd[cmd.index("gnatprove"):]
    actual, notes = Counter(), Counter()
    for r in sarif["results"]:
        loc, = r["locations"]
        site = loc["physicalLocation"]
        reg = site["region"]
        pos = (site["artifactLocation"]["uri"], reg["startLine"], reg["startColumn"])
        if r["level"] == "warning":
            assert r["kind"] == "open"
            notes[r["ruleId"], *pos] += 1
        else:
            assert r["level"] == "none" and not r.get("suppressions")
            entity, = loc["logicalLocations"]
            actual[r["kind"], r["ruleId"], entity["name"], *pos] += 1
    assert actual == records and notes == warnings
    total = re.search(r"^Total +(.+)$", files["gnatprove.out"], re.M)[1].split()
    assert (int(total[0]), int(total[1]), int(total[3])) == (flow+proof,flow,proof-len(issues))
    assert total[-2:] == (["2","(1%)"] if failed else [".","."])
    leaves = sessions(files["sessions"], failed)
    return entities, (flow,proof,branches,len(files["sessions"]),leaves,warnings.total())


def main():
    archive = parse(lzma.decompress((HERE / "records.json.xz").read_bytes()))
    with tempfile.TemporaryDirectory() as work:
        check_inputs(archive["runs"], Path(work))
    expected = {"proof1":(53,337,927,27,1038,14), "refined":(53,340,938,27,1049,14),
                "caller":(5,23,63,1,69,131)}
    assert archive["proof"].keys() == expected.keys()
    for group in expected:
        files = archive["proof"][group]
        names, stats = reports(files, archive["runs"][group]["command"], group == "proof1")
        print(group, stats)
        assert stats == expected[group]
        if group == "caller":
            assert names == {"Silver_Output_Profile.Literal_At"}
        else:
            assert len(names) == 30 and {"Silver_Output_Lexical.Literal_Length",
                "Silver_Output_Lexical.Match_Sized_Literal","Silver_Procedure_Bindings.Lookup"} <= names
    result = archive["results"]
    assert result["comparison"] == exercise()
    assert result["initial"].count("raised CONSTRAINT_ERROR") == 4
    assert result["initial"].count("silver_output_lexical.adb:153 range check failed") == 1
    assert result["initial"].count("silver_output_lexical.adb:166 range check failed") == 3
    assert result["refined"].splitlines()[:8] == result["initial"].splitlines()[:8]
    assert result["refined"].splitlines()[8:] == [s + " matched=FALSE decoded= 4096" for s in
        ("ordinary over", "escaped over", "unterminated over", "guard")]
    print(len(result["comparison"]["rows"]), "cases", result["comparison"]["accepted"], "accepted")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
