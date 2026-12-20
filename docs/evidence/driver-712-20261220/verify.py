"""Check the #712 driver's retained Linux results offline, with assertions enabled."""
from collections import Counter
from copy import deepcopy
import json
import lzma
from pathlib import Path
import tempfile
import xml.etree.ElementTree as ET

from record import CASES, HERE, MODES, SCOPE, TOOLS, collect, replay
from exercise_driver import original
from prepare import ROOT, sources
from scripts.check_evidence import big_integer_validity

LIBS = ["silver_io.ads","silver_io.adb","silver_output_libc.ads","silver_arguments.ads",
        "silver_arguments.adb","silver_runtime.ads"]
REPORTS = ["main~1","silver_io","silver_output_libc","silver_arguments","silver_runtime"]
SNAPSHOT = (["read original","write main.adb","read main.adb"] +
            [action+n for action in ("write ","read ") for n in LIBS] + ["write program.gpr"])
AUDIT = (["child 0"] + ["read obj/gnatprove/"+n+".spark" for n in REPORTS] +
         ["read "+n for n in LIBS] + ["read main.adb"])
BUILD = ["child 0","read main.adb"]
INSTALL = "$HOST/.silver/linux-x86_64/"
EXPECTED = {"main__update":2, "silver_arguments__first_or_default":32,
            "silver_arguments__input_is_valid":4, "silver_arguments__is_message":3,
            "silver_io__put":53,"silver_io__put_line":64}


def check_sources(data, work):
    runs = data["stages"]
    assert set(runs) == set(MODES+SCOPE)
    for variant in CASES:
        sources(work/variant, "local" if variant=="candidate" else variant)
    assert len({r["run"] for r in runs.values()})==len(runs)
    for k,r in runs.items():
        failed = k=="local"
        assert r["affinity"]==[4,5,6,7] and r["workers"]==4
        assert r["outcome"]==("failure" if failed else "success")
        if failed:
            assert len(r["diagnostics"])==4 and all("silver.adb:67:" in m for m in r["diagnostics"])
            assert "expected type universal integer" in r["diagnostics"][0]
            assert collect.digest(data["pilot"].encode())==r["inputs"]["$LAB/tree/"+str((HERE/"prepare.py").relative_to(ROOT))]
            continue
        assert not r["diagnostics"] and r["tools"]==runs["candidate"]["tools"]
        copy = "candidate" if k in SCOPE else k.removeprefix("test-")
        base = work/copy
        paths = r["inputs"]
        assert len(paths)==(174 if k in SCOPE else 186 if k.startswith("test-") else 180)
        for p in (base/"src").iterdir():
            assert paths[f"$LAB/{copy}/src/{p.name}"]==TOOLS["digest"](p)
        for path,sha in paths.items():
            if path.startswith(("$HOST/scripts/","$LAB/tree/")):
                target = ROOT/path.split("/",1)[1].removeprefix("tree/")
                assert TOOLS["digest"](target)==sha, path
            if path.startswith("$LAB/"+copy+"/"):
                if "/.silver/" not in path:
                    assert TOOLS["digest"](work/path.removeprefix("$LAB/"))==sha
                elif "/generated/" in path:
                    assert runs[copy]["inputs"][path]==sha
    assert runs["fault"]["inputs"]["$LAB/fault/src/silver.adb"]==runs["candidate"]["inputs"]["$LAB/candidate/src/silver.adb"]


def check_session(xml, stem):
    s=ET.fromstring(xml)
    file, = s.findall("file")
    assert [p.get("name") for p in file.findall("path")]==["..",stem+".gnat-json"]
    provers = {p.get("id"):p.get("name") for p in s.findall("prover")}
    assert all(n.get("proved")=="true" for n in s.iter() if n.tag in ("file","theory","goal","transf"))
    leaves = [g for g in s.iter("goal") if not g.findall("transf")]
    assert leaves
    for g in leaves:
        assert any(provers[p.get("prover")] in ("CVC5","Z3","altergo","Trivial")
                   and p.find("result").get("status")=="valid" for p in g.findall("proof")),stem
    return len(leaves)


def success(r, source, tools):
    assert r["opens"]==SNAPSHOT+AUDIT+BUILD+["read "+n for n in LIBS]
    assert r["snapshot"]==r["source"] and r["product"]
    assert r["log"].endswith("Source: $CASE/main.adb\nProof: $CASE/obj/gnatprove/main~1.spark\nExecutable: $CASE/bin/main\n")
    replay.CASES["trial"]=source
    sites=replay.verify_source("trial",r)
    replay.reports(r,sites)
    assert replay.endpoints(r["files"],sites)==447
    assert set(r["sessions"])==set(EXPECTED)
    for stem,text in r["sessions"].items():
        assert check_session(text,stem)==EXPECTED[stem]
        assert r["manifest"]["obj/gnatprove/"+stem+"/why3session.xml"] == [len(text.encode()),collect.digest(text.encode())]
    assert r["files"]["why3session.xml"]==r["sessions"]["main__update"]
    for name in replay.REPORTS | {"main__update.gnat-json","gnatprove.out"}:
        raw=r["files"][name].encode()
        assert r["manifest"]["obj/gnatprove/"+name]==[len(raw),collect.digest(raw)]
    def selected(name):
        return [p for p in r["trace"]["processes"] if p["name"]==name]
    proof, = selected("gnatprove")
    assert proof["sha256"]==tools[INSTALL+"image-tools/bin/gnatprove"]
    assert replay.parse(proof["args"])[1:]==replay.FLAGS
    assert tools[INSTALL+"compiler/bin/silver_image_adapter"] in [p["sha256"] for p in selected("gnatwhy3")]
    assert len(selected("cvc5"))==2
    assert len(selected("gprbuild"))==4 and len(selected("gnat1"))==len(selected("gnat2why"))==2
    for name in ("gprbuild","gnat1","gnat2why"):
        assert all("$CASE/main.adb" in p["reads"] for p in selected(name))
    assert replay.parse(selected("gprbuild")[-1]["args"])[1:]==[
        "-P","$CASE/program.gpr","-p","-j1","-cargs:Ada","-gnatdM"]
    return sites


def negative(r,label,source):
    assert r["stats"]["exit"]==3 and "execute" not in r
    assert not any(text in r["log"] for text in ("Proof: ","Source: ","Executable: "))
    assert r["product"]==(label=="build-change")
    changed = label in ("proof-change","build-change")
    expected = source[:4097]+b"u"+source[4098:] if changed else source
    assert r["snapshot"].encode()==expected
    assert r["log"].startswith("Accepted: silver.\n")
    if label=="tool-error":
        assert "injected tool failure" in r["log"] and not r["reports"]
        assert r["opens"]==SNAPSHOT+["child 1"]
        assert "toolchain or implementation defect" in r["log"]
        return
    assert "Success: all checks proved (67 checks)." in r["log"]
    if label=="missing":
        assert r["opens"]==SNAPSHOT+["child 0"]
        assert set(r["reports"])==replay.REPORTS-{"main~1.spark"}
        assert r["withheld"] and "injected missing gnatprove "+r["withheld"] in r["log"]
        assert "missing or incomplete proof evidence" in r["log"]
    else:
        assert changed and source!=expected and set(r["reports"])==replay.REPORTS
        assert r["opens"]==SNAPSHOT+AUDIT+(BUILD if r["product"] else [])
        step,phase=("gprbuild","compilation") if r["product"] else ("gnatprove","verification")
        assert "injected "+label+" "+step+" "+collect.digest(source) in r["log"]
        assert "source changed during "+phase in r["log"]


def trials(data):
    rows=data["trials"]
    assert set(rows)=={v+"/"+k for v,cases in CASES.items() for k,_ in cases}
    names=set()
    for variant,cases in CASES.items():
        tools=data["stages"]["test-"+variant]["inputs"]
        for label,size in cases:
            key=variant+"/"+label
            r=rows[key]
            assert r["driver"]==tools["$LAB/"+variant+"/.silver/linux-x86_64/compiler/bin/silver"]
            src=original(label,size)
            assert len(src)==size and r["source"].encode()==src and r["stats"]["guard"] is None
            if variant=="fault":
                negative(r,label,src)
            elif label=="edge" or (variant=="candidate" and label=="later"):
                sites=success(r,src,tools)
                if label=="later":
                    assert sites==[(70,18)] and src[4097:4103]==b"Update" and src[4105:4106]==b"X"
                    assert collect.digest(src)=="e16f1fc742e85a319edd208717b17f51388cf30b77fbeafc23ba6115fb8fda85"
                print(key,sites,"67 checks, 158 leaves")
            else:
                assert r["stats"]["exit"]==2 and not r["stats"]["created"] and "execute" not in r
                assert r["opens"]==["read original"] and r["log"]=="Rejected: source is outside the Silver catalogue.\n"
                continue
            name, = r["stats"]["created"]
            assert name.startswith("program-") and name not in names
            names.add(name)
    assert len(names)==7


def verify_unit(key,files,command):
    opts=command[command.index("gnatprove"):]
    assert opts==["gnatprove","-P","$LAB/candidate/silver.gpr","-XSILVER_HOST=linux-x86_64",
        "--subdirs=explore/"+key,"--mode=all","--report=all","--warnings=error",
        "--checks-as-errors=on","--level=2","--timeout=60","--memlimit=4000","--steps=100000",
        "--no-loop-unrolling","--no-inlining",*(["--limit-subp=silver.adb:63"] if key=="snapshot" else []),
        "-u","silver.adb","-j4"]
    assert set(files)=={"silver.spark","gnatprove.sarif","gnatprove.out","sessions"}
    doc=replay.parse(files["silver.spark"])
    assert doc["progress"]=="PROGRESS_PROOF" and doc["stop_reason"]=="STOP_REASON_NONE"
    assert not any(doc[k] for k in ("pragma_assume","skip_proof","skip_flow_proof"))
    assert set(doc["spark"].values())=={"all"}
    checks,notes=Counter(),Counter()
    for kind in ("flow","proof"):
        for r in doc[kind]:
            idx=" "+str(r["entity"])
            assert idx in doc["spark"] and r["severity"]=="info"
            assert r["how_proved"]==("flow" if kind=="flow" else "prover")
            assert not {"justification","justified","suppressed","annot_kind","justif_msg"} & r.keys()
            owner=doc["entities"][idx]["name"]
            checks[r["rule"],owner,r["file"],r["line"],r["col"]]+=1
            if kind=="proof":
                assert r["check_tree"]
                for branch in r["check_tree"]:
                    assert not branch["transformations"]
                    assert any(p in ("CVC5","Z3","altergo","Trivial") and result["result"]=="Valid"
                               for p,result in branch["proof_attempts"].items())
    for r in doc["warn_error"]:
        assert r["severity"]=="warning"
        site=r["rule"],r["file"],r["line"],r["col"]
        if r["rule"]=="error":
            assert big_integer_validity(*site,r["message"])
        else:
            assert r["rule"] in ("contracts-recursive","numeric-variant","operator-reassociation")
        notes[site]+=1
    sarif,=replay.parse(files["gnatprove.sarif"])["runs"]
    inv,=sarif["invocations"]
    assert inv["exitCode"]==0 and inv["executionSuccessful"] and inv["commandLine"].split()==opts
    actual,advisories=Counter(),Counter()
    for item in sarif["results"]:
        loc,=item["locations"]
        site=loc["physicalLocation"]
        pos=site["artifactLocation"]["uri"],site["region"]["startLine"],site["region"]["startColumn"]
        if item["kind"]=="open":
            assert item["level"]=="warning"
            if item.get("suppressions"):
                assert item["ruleId"] in ("contracts-recursive","numeric-variant")
                assert item["suppressions"]==[{"kind":"external"}]
            advisories[item["ruleId"],*pos]+=1
        else:
            assert item["kind"]=="pass" and item["level"]=="none" and not item.get("suppressions")
            name,=loc["logicalLocations"]
            actual[item["ruleId"],name["name"],*pos]+=1
    assert checks==actual and notes==advisories
    flow,proof=len(doc["flow"]),len(doc["proof"])
    total,=[s.split() for s in files["gnatprove.out"].splitlines() if s.startswith("Total ")]
    assert (total[1],total[2],total[4])==tuple(map(str,(flow+proof,flow,proof)))
    assert total[-2:]==[".","."]
    leaves={k:check_session(s,k) for k,s in files["sessions"].items()}
    assert leaves["silver__same_source"]==35
    print(key,flow,proof,Counter(w["rule"] for w in doc["warn_error"]),len(leaves),sum(leaves.values()))
    return flow,proof,leaves


def reject(function,*args):
    try:
        function(*args)
    except AssertionError:
        return
    raise AssertionError("Negative control passed")


def main():
    data=replay.parse(lzma.decompress((HERE/"records.json.xz").read_bytes()))
    with tempfile.TemporaryDirectory() as work:
        check_sources(data,Path(work))
    trials(data)
    assert set(data["proof"])==set(SCOPE)
    for k,f in data["proof"].items():
        cmd=data["stages"][k]["command"]
        counts=verify_unit(k,f,cmd)
        assert counts==EXPECTED_DRIVER[k]
        damaged=deepcopy(f)
        name="silver__same_source"
        damaged["sessions"][name]=damaged["sessions"][name].replace('proved="true"','proved="false"',1)
        reject(verify_unit,k,damaged,cmd)
    damaged=deepcopy(data)
    damaged["trials"]["candidate/later"]["snapshot"]=data["trials"]["candidate/edge"]["snapshot"]
    reject(trials,damaged)
    damaged=deepcopy(data)
    damaged["trials"]["candidate/later"]["opens"].pop()
    reject(trials,damaged)
    damaged=deepcopy(data)
    damaged["trials"]["fault/missing"]["log"]+="Executable: unexpected\n"
    reject(trials,damaged)
    print("Three publications, four membership rejections, four failures without publication. Negative replay checks passed.")
