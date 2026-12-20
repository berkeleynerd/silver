"""Run or replay the actual standalone report probe over original and projected bytes."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
import re

ROOT = Path(__file__).resolve().parents[3] if __name__ != "__main__" else Path(sys.argv[1])
EV = ROOT / "docs/evidence"
sys.path.insert(0, str(EV / "report-match-699-20261220"))
import exercise as matching
from collect import digest
from trials import inputs

prior = matching.prior


def capture(folder):
    project = folder / "project"
    report = project / "obj/gnatprove"
    paths = [*report.glob("*.spark"), report / "gnatprove.out", report / "gnatprove.sarif",
             report / "main__update.gnat-json", report / "main__update/why3session.xml"]
    expected = inputs(4265, True)
    assert all((project / n).read_bytes() == data for n,data in expected.items())

    def clean(path):
        return path.read_text().replace(str(project), "$CASE")

    return dict(files={p.name:clean(p) for p in paths},
                report_hashes={p.name:digest(p.read_bytes()) for p in paths},
                original={n:digest(data) for n,data in expected.items()},
                stats={k:prior.parse(clean(folder / (k+".json"))) for k in ("prove","build","execute")},
                logs={k:clean(folder / (k+".log")) for k in ("prove","build","execute")},
                binary=digest((project / "bin/main").read_bytes()))


def direct(record):
    data = inputs(4265, True)
    assert record["original"] == {n:digest(b) for n,b in data.items()}
    src = data["main.adb"]
    files = record["files"]
    assert set(files) == prior.REPORTS | {
        "gnatprove.out","gnatprove.sarif","main__update.gnat-json","why3session.xml"}
    for k,v in files.items():
        if "$CASE" not in v:
            assert digest(v.encode()) == record["report_hashes"][k]
    args = ["gnatprove", *["--memlimit=4000" if opt=="--memlimit=1000" else opt for opt in prior.FLAGS]]
    for k,argv in (("prove",args),("build",["gprbuild","-P","$CASE/program.gpr","-p","-j1","-cargs:Ada","-gnatdM"]),
                   ("execute",["$CASE/bin/main"])):
        stat = record["stats"][k]
        assert stat["exit"] == 0 and stat["guard"] is None and stat["argv"] == argv
    assert "Success: all checks proved (67 checks)." in record["logs"]["prove"]
    assert "Bind\n" in record["logs"]["build"] and "Link\n" in record["logs"]["build"]
    assert not record["logs"]["execute"] and record["binary"]
    with tempfile.TemporaryDirectory() as scratch:
        for k, v in files.items():
            (Path(scratch) / k).write_text(v)
        stats = prior.audit_reports(Path(scratch), prior.UNITS, {"silver_output_libc","silver_runtime"},
            application_kind="assigned", application_functions=(), application_procedures={"Update":()},
            application_formals={"Update":(("X","in out"),)}, indexed_main=True)
        assert (stats["units"],stats["flow_checks"],stats["proof_checks"]) == (5,19,48)
    sarif, = prior.parse(files["gnatprove.sarif"])["runs"]
    call, = sarif["invocations"]
    assert call["commandLine"].split() == args and call["executionSuccessful"] and call["exitCode"] == 0
    sites = [(r["ruleId"],r["kind"],loc["physicalLocation"]["region"]["startLine"],
              loc["physicalLocation"]["region"]["startColumn"]) for r in sarif["results"]
             for loc in r.get("locations",[]) if loc["physicalLocation"]["artifactLocation"]["uri"]=="main.adb"]
    assert sites == [("VC_RANGE_CHECK","pass",70,18)]
    labels = re.findall(r'GP_Check:[^"]+', files["main__update.gnat-json"])
    assert labels == ["GP_Check:0:VC_RANGE_CHECK:main.adb:70:18"]
    tree = ET.fromstring(files["why3session.xml"])
    prover, = tree.findall("prover")
    assert (prover.get("name"),prover.get("steplimit"),prover.get("memlimit")) == ("CVC5","3515000","4000")
    assert [p.get("name") for p in tree.findall("file/path")] == ["..","main__update.gnat-json"]
    assert all(p.get("proved") == "true" for p in tree.iter() if p.tag in ("file","theory","goal","transf"))
    split, = tree.findall("file/theory/goal/transf")
    assert split.get("name") == "split_goal_wp_conj"
    assert [p.get("name") for p in split.findall("goal")] == ["def'vc.0","def'vc.1"]
    for child in split.findall("goal"):
        proof, = child.findall("proof")
        result, = proof.findall("result")
        assert proof.get("prover") == prover.get("id") and result.get("status") == "valid"
        assert 0 < int(result.get("steps")) <= 3515000
    return src,files["main~1.spark"].encode()


def matrix(fresh, lab=None, work=None):
    cases = {name:(src,raw) for name,src,raw in matching.originals() if len(src) <= 4265}
    cases["later"] = direct(fresh)
    assert list(cases) == ["base","below","edge","indexed","default","later"]
    probes = {k:matching.Probes(lab / k / "bin", work) for k in ("control","local")} if lab else {}
    result = {}

    def compare(label, src, raw, *, expected=True, problem=None, snapshot=None):
        pos,n,f = matching.locate(src)
        issue = matching.audit_failure(src, raw, pos)
        assert issue == problem, (label, issue)
        if snapshot is None:
            snapshot = src
        projected = matching.expected_projection(raw) if problem != "check count" else raw
        expected_table = (f"accepted 1 1 1 1 {pos} {pos+n} {f} {f+1} INPUT_OUTPUT INTEGER_KIND 0 9 0"
                          f" original {pos} {n} {f} 1\n").encode()
        row = dict(bytes=len(src), source=digest(src), snapshot_matches=src==snapshot,
                   raw=[len(raw),digest(raw)], projected=[len(projected),digest(projected)],
                   positions=[pos,pos+n,f,f+1], independent_issue=issue)
        for k in ("control","local"):
            want = expected and (k=="local" or len(src)<=4096)
            accepted = [want,want]
            if lab:
                probe = probes[k]
                original = work / "main.adb"
                original.write_bytes(src)
                child = subprocess.run([probe.binaries / "read_table", original], cwd=work,
                                       capture_output=True,timeout=15,check=True)
                assert not child.stderr and child.stdout == expected_table and original.read_bytes()==src
                assert probe.project(raw) == projected
                accepted = [probe.run("library_reports_probe","procedures",src,data=text)
                            for text in (raw,projected)]
                assert accepted == [want,want], (label,k,accepted,want)
            row[k] = accepted
        result[label] = row

    for name,(src,raw) in cases.items():
        compare(name,src,raw)
    for name in ("edge","later"):
        src,raw = cases[name]
        for fault,diagnostic in (("name","name"),("declaration","declaration location"),
                ("row","check count"), ("leaf","raw leaves"), ("coverage","unit coverage"),
                ("owner","check owner or kind"),("coordinate","check location")):
            doc = prior.parse(raw)
            row, = doc["proof"]
            entry = doc["entities"][" 1"]
            if fault == "name":
                entry["name"] = "Main.Updata"
            elif fault == "declaration":
                entry["sloc"][0]["line"] += 1
            elif fault == "row":
                doc["proof"] = []
            elif fault == "leaf":
                row["check_tree"].pop()
            elif fault == "coverage":
                del doc["spark"][" 1"]
            elif fault == "owner":
                row["entity"] = 2
            else:
                row["check_col"] += 1
            compare(name+"-"+fault,src,json.dumps(doc).encode(),problem=diagnostic,
                    expected=fault not in ("name","coverage"))
    # Stale pairs. Same name, different source. Only the identity check catches both.
    for case,other in (("edge","below"),("later","indexed")):
        src = cases[case][0]
        snapshot,raw = cases[other]
        assert src != snapshot
        compare("stale-"+case,src,raw,snapshot=snapshot,
                problem="declaration location" if case=="later" else None)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lab,work = map(Path,sys.argv[2:])
    fresh = capture(lab / "direct")
    results = matrix(fresh,lab,work)
    assert fresh == capture(lab / "direct")
    (work / "results.json").write_text(json.dumps(results,sort_keys=True)+"\n")
    print(len(results), "rows. Later name", results["later"])
