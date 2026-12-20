"""Check the #710 report policy campaign offline, retaining the region boundary."""
from collections import Counter
from copy import deepcopy
import lzma
from pathlib import Path
import tempfile
import xml.etree.ElementTree as ET

from compare_policy import ROOT, matrix, prior
from materialize import setup
from record import COUNTS, GROUPS, tools
from scripts.check_evidence import big_integer_validity

HERE = Path(__file__).resolve().parent
LAB = "$LAB/policy/"
UNIT = "silver_library_reports"
BODY = UNIT + ".adb"
STATS = {  # flow, proof, check-tree branches, session files including out-of-region
    "lookup":(470,26,56,290), "spelling":(1,3,8,1), "raw":(2,5,7,1), "mixed":(1,20,54,1)
}
TARGETS = {
    "lookup":{"Source_Name_Valid":(1,2),"Procedure_Spelling":(5,15),
              "Procedure_Name_Model":(7,15),"Procedure_Name":(13,35)},
    "spelling":{"Raw_Procedure_Spelling":(3,11)},
    "raw":{"Raw_Procedure_Name":(5,10)},
    "mixed":{"Mixed_Procedure_Name":(20,62)},
}
OPTIONS = {"lookup":"--limit-region="+BODY+":1595:1647",
           **{k:"--limit-subp="+BODY+":"+str(n) for k,n in
              (("spelling",4078),("raw",4086),("mixed",5898))}}


def check_inputs(data, scratch):
    stages = data["stages"]
    assert stages.keys() == COUNTS.keys()
    for key, rec in stages.items():
        assert rec["outcome"] == "success" and rec["tools"] == stages["lookup"]["tools"]
        assert len(rec["inputs"]) == COUNTS[key]
        affinity = [3] if key == "direct" else list(range(4,8) if key in ("lookup","local","control") else range(4))
        assert rec["workers"] == len(affinity) and rec["affinity"] == affinity
        if key in (*GROUPS,"control","local"):
            path = scratch / key
            setup(ROOT, path, "control" if key=="control" else "local")
            for unit in (path / "src").iterdir():
                assert LAB+key+"/src/"+unit.name in rec["inputs"]
        for name, value in rec["inputs"].items():
            if name.startswith(("$HOST/.", "/usr/bin/", LAB+"direct/")) or "/bin/" in name:
                continue
            for prefix, base in [("$HOST/scripts/",ROOT/"scripts"),("$LAB/tree/",ROOT),
                                 (LAB+"evidence/",HERE), (LAB,scratch)]:
                if name.startswith(prefix):
                    assert tools["digest"](base / name[len(prefix):]) == value, name
                    break
            else:
                raise AssertionError(name)
    # Only one overload in one file changed between the linked copies.
    for f in (scratch/"control/src").iterdir():
        other = scratch/"local/src"/f.name
        assert (f.read_bytes() != other.read_bytes()) == (f.name == BODY)
    checks = stages["test"]["inputs"]
    for k in ("control","local"):
        for exe in ("read_table","library_reports_probe","report_projection_probe"):
            assert LAB+k+"/bin/"+exe in checks
    base = LAB+"direct/project/"
    for name,sha in data["direct"]["original"].items():
        assert checks[base+name] == sha
    for name,sha in data["direct"]["report_hashes"].items():
        rel = "main__update/"+name if name=="why3session.xml" else name
        assert checks[base+"obj/gnatprove/"+rel] == sha
    assert checks[base+"bin/main"] == data["direct"]["binary"]


def proof(key, files, command):
    doc = prior.parse(files[UNIT+".spark"])
    assert doc["progress"]=="PROGRESS_PROOF" and doc["stop_reason"]=="STOP_REASON_NONE"
    assert not any(doc[k] for k in ("pragma_assume","skip_proof","skip_flow_proof"))
    assert set(doc["spark"].values()) == {"all"}
    assert OPTIONS[key] in command and "--checks-as-errors=on" in command and "--memlimit=4000" in command
    expected = Counter({name:v[0] for name,v in TARGETS[key].items()})
    found, checks, notes = Counter(),Counter(),Counter()
    branches = 0
    for kind in ("proof","flow"):
        for r in doc[kind]:
            index = " "+str(r["entity"])
            assert index in doc["spark"]
            entity = doc["entities"][index]["name"]
            assert r["severity"]=="info" and r["how_proved"]==("flow" if kind=="flow" else "prover")
            assert not {"justification","justified","suppressed","annot_kind","justif_msg"} & r.keys()
            checks[r["rule"],entity,r["file"],r["line"],r["col"]] += 1
            if kind=="proof":
                assert r["file"]==BODY and r["check_tree"]
                if key=="lookup":
                    assert 1595 <= r["line"] <= 1647
                found[entity.removeprefix("Silver_Library_Reports.")] += 1
                for branch in r["check_tree"]:
                    assert not branch["transformations"]
                    assert any(k in ("CVC5","Z3","altergo","Trivial") and a["result"]=="Valid"
                               for k,a in branch["proof_attempts"].items())
                    branches += 1
    assert found == expected
    flow,proved,count,number = STATS[key]
    assert (len(doc["flow"]),len(doc["proof"]),branches,len(files["sessions"])) == STATS[key]
    total, = [line.split() for line in files["gnatprove.out"].splitlines() if line.startswith("Total ")]
    assert (total[1],total[2],total[4]) == tuple(map(str,(flow+proved,flow,proved)))
    assert total[-2:]==[".","."]
    for r in doc["warn_error"]:
        assert r["severity"]=="warning"
        site = (r["rule"],r["file"],r["line"],r["col"])
        if r["rule"]=="error":
            assert big_integer_validity(*site,r["message"])
        else:
            assert r["rule"] in ("operator-reassociation","contracts-recursive","numeric-variant")
        notes[site] += 1
    assert notes.total() == (785 if key=="lookup" else 58)
    sarif, = prior.parse(files["gnatprove.sarif"])["runs"]
    inv, = sarif["invocations"]
    assert inv["exitCode"]==0 and inv["executionSuccessful"]
    assert inv["commandLine"].split() == command[command.index("gnatprove"):]
    actual, warnings = Counter(),Counter()
    for item in sarif["results"]:
        loc, = item["locations"]
        site = loc["physicalLocation"]
        reg = site["region"]
        pos = site["artifactLocation"]["uri"],reg["startLine"],reg["startColumn"]
        if item["kind"]=="open":
            assert item["level"]=="warning"
            warnings[item["ruleId"],*pos] += 1
        else:
            assert item["kind"]=="pass" and item["level"]=="none" and not item.get("suppressions")
            e, = loc["logicalLocations"]
            actual[item["ruleId"],e["name"],*pos] += 1
    assert checks==actual and notes==warnings
    # A region command also creates sessions for unrelated, unselected routines.
    for name,(_,leaves) in TARGETS[key].items():
        stem = UNIT+"__"+name.lower()+("__2" if name=="Source_Name_Valid" else "")
        xml = ET.fromstring(files["sessions"][stem])
        provers = {p.get("id"):p.get("name") for p in xml.findall("prover")}
        file, = xml.findall("file")
        assert [p.get("name") for p in file.findall("path")]==["..",stem+".gnat-json"]
        theory, = file.findall("theory")
        root, = theory.findall("goal")
        split, = root.findall("transf")
        assert split.get("name")=="split_goal_wp_conj"
        assert all(n.get("proved")=="true" for n in (file,theory,root,split))
        goals = split.findall("goal")
        assert [g.get("name") for g in goals]==[f"def'vc.{i}" for i in range(leaves)]
        for g in goals:
            assert g.get("proved")=="true" and not g.findall("transf")
            assert any(provers[p.get("prover")] in ("Trivial","Z3","CVC5","altergo")
                       and p.find("result").get("status")=="valid" for p in g.findall("proof"))


def main():
    data = prior.parse(lzma.decompress((HERE/"records.json.xz").read_bytes()))
    with tempfile.TemporaryDirectory() as work:
        check_inputs(data,Path(work))
    assert set(data["proof"]) == set(GROUPS)
    for key, files in data["proof"].items():
        proof(key,files,data["stages"][key]["command"])
        print(key,STATS[key],sum(v[1] for v in TARGETS[key].values()),"selected leaves")
    damaged = deepcopy(data["proof"]["mixed"])
    stem = UNIT+"__mixed_procedure_name"
    damaged["sessions"][stem] = damaged["sessions"][stem].replace('proved="true"','proved="false"',1)
    try:
        proof("mixed",damaged,data["stages"]["mixed"]["command"])
    except AssertionError:
        pass
    else:
        raise AssertionError("Accepted failed mixed proof")
    assert matrix(data["direct"]) == data["cases"]
    print(len(data["cases"]), "comparisons, 5 fresh SPARK reports, 67 checks, 2 range leaves")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
