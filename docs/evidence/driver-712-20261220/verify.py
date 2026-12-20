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


DRIVER_LEAVES = {
    "silver":247, "silver__compile":466, "silver__execute":20, "silver__lower_name":41,
    "silver__same_source":35, "silver__sibling_prefix":40,
    "silver__compile__B_2__read_proof":66, "silver__compile__B_2__build":53,
    "silver__compile__B_2__same_package_sources":87, "silver__compile__B_2__read_package_proof":52,
    "silver__compile__B_2__publish":91, "silver__compile__B_2__prove":22,
    "silver__compile__B_2__write_package_sources":60,
}
RECHECK_LEAVES = DRIVER_LEAVES | {
    "silver":260,"silver__compile":487,"silver__compile__B_2__publish":92,
}
EXPECTED_DRIVER = {
    "driver":(46,239,DRIVER_LEAVES),
    "recheck":(46,239,RECHECK_LEAVES),
    "command":(46,1,RECHECK_LEAVES),
    "snapshot":(4,8,{"silver__same_source":35}),
}


def check_sources(data, work):
    runs = data["stages"]
    assert set(runs) == set(MODES+SCOPE)
    for variant in CASES:
        sources(work/variant, "local" if variant=="candidate" else variant)
    assert len({r["run"] for r in runs.values()})==len(runs)
    for k,r in runs.items():
        failed = k in ("local","driver","recheck")
        assert r["affinity"]==[4,5,6,7] and r["workers"]==4
        assert r["outcome"]==("failure" if failed else "success")
        if k=="local":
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
    # Verify identical actual inputs for all three private driver inspections.
    def inspected(k):
        return {path:value for path,value in runs[k]["inputs"].items()
                if path.startswith("$LAB/candidate/")}
    assert inspected("driver")==inspected("snapshot")==inspected("recheck")==inspected("command")
    assert runs["fault"]["inputs"]["$LAB/fault/src/silver.adb"]==runs["candidate"]["inputs"]["$LAB/candidate/src/silver.adb"]


def check_session(xml, stem, limited=None):
    s=ET.fromstring(xml)
    file, = s.findall("file")
    assert [p.get("name") for p in file.findall("path")]==["..",stem+".gnat-json"]
    provers = {p.get("id"):p.get("name") for p in s.findall("prover")}
    theory, = file.findall("theory")
    root, = theory.findall("goal")
    missing=[]
    def visit(g):
        children=g.findall("transf")
        if children:
            step,=children
            rows=step.findall("goal")
            assert rows and [r.get("name") for r in rows]==[g.get("name")+"."+str(i) for i in range(len(rows))]
            ok=all([visit(r) for r in rows])
            assert (step.get("proved")=="true")==ok
        else:
            ok=any(provers[p.get("prover")] in ("CVC5","Z3","altergo","Trivial")
                   and p.find("result").get("status")=="valid" for p in g.findall("proof"))
            if not ok:
                missing.append(g.get("name"))
        assert (g.get("proved")=="true")==ok
        return ok
    proved=visit(root)
    assert (file.get("proved")=="true")==(theory.get("proved")=="true")==proved
    if limited:
        failed_index=200 if limited=="driver" else 202
        last=204 if limited=="driver" else 205
        assert missing==[f"def'vc.{failed_index}.0",*[f"def'vc.{i}" for i in range(failed_index+1,last+1)]]
        split,=root.findall("transf")
        part=split.findall("goal")[failed_index]
        outcome="steplimitexceeded" if limited=="driver" else "timeout"
        assert {provers[p.get("prover")]:p.find("result").get("status") for p in part.findall("proof")}=={
            k:outcome for k in ("Z3","CVC5","altergo")}
        assert all(not e.findall("proof") for e in split.findall("goal")[failed_index+1:last+1])
        if limited=="recheck":
            assert any(provers[p.get("prover")]=="Z3" and p.find("result").get("status")=="valid"
                       for p in split.findall("goal")[201].findall("proof"))
    else:
        assert not missing
    return sum(1 for g in s.iter("goal") if not g.findall("transf"))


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


def trials(data, *, show=False):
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
                if show:
                    print(key,sites,"67 checks, 158 leaves")
            else:
                assert r["stats"]["exit"]==2 and not r["stats"]["created"] and "execute" not in r
                assert r["opens"]==["read original"] and r["log"]=="Rejected: source is outside the Silver catalogue.\n"
                continue
            name, = r["stats"]["created"]
            assert name.startswith("program-") and name not in names
            names.add(name)
    assert len(names)==7


def command_goals(xml, stem):
    """The line selector also writes unattempted goals outside its scope."""
    session=ET.fromstring(xml)
    provers={p.get("id"):p.get("name") for p in session.findall("prover")}
    file,=session.findall("file")
    assert [p.get("name") for p in file.findall("path")]==["..",stem+".gnat-json"]
    theory,=file.findall("theory")
    root,=theory.findall("goal")
    split,=root.findall("transf")
    assert split.get("name")=="split_goal_wp_conj"
    selected=set(range(201,206)) if stem=="silver__compile" else set()
    solved=set()
    rows=split.findall("goal")
    assert len(rows)==RECHECK_LEAVES[stem]
    for i,row in enumerate(rows):
        assert row.get("name")=="def'vc."+str(i) and not row.findall("transf")
        attempts=row.findall("proof")
        if attempts:
            p,=attempts
            prover=provers[p.get("prover")]
            assert p.find("result").get("status")=="valid"
            assert prover==("Z3" if i in selected else "Trivial")
            if prover=="Z3":
                solved.add(i)
        assert (row.get("proved")=="true")==bool(attempts)
    assert solved==selected
    return len(rows)


def coverage(data):
    """Match the translated tasks and split positions before comparing outcomes."""
    first,second=(data["generated"][k] for k in ("recheck","command"))
    assert first==second and set(first)==set(RECHECK_LEAVES)
    assert sum(row[0] for row in first.values())==63350636
    assert first["silver__compile"][1]=="fe99a50ef6782213d10bffb235d917e4d438ddf44971ff3ff73b1eab97d1942d"
    for stem in first:
        left,right=(ET.fromstring(data["proof"][k]["sessions"][stem]) for k in ("recheck","command"))
        def identities(s):
            theory,=s.findall("file/theory")
            root,=theory.findall("goal")
            split,=root.findall("transf")
            return (theory.get("name"),root.get("name"),split.get("name"),
                    [g.get("name") for g in split.findall("goal")])
        assert identities(left)==identities(right)


def verify_unit(key,files,command):
    opts=command[command.index("gnatprove"):]
    failed=key in ("driver","recheck")
    column=12 if key=="driver" else 51
    config=(["--level=2","--prover=cvc5,z3,altergo","--timeout=60","--memlimit=4000"] if key=="recheck"
            else ["--level=2","--timeout=60","--memlimit=4000","--steps=100000","--no-loop-unrolling","--no-inlining"])
    if key=="command":
        config=["--level=2","--prover=z3","--timeout=300","--memlimit=4000","--limit-line=silver.adb:587"]
    assert opts==["gnatprove","-P","$LAB/candidate/silver.gpr","-XSILVER_HOST=linux-x86_64",
        "--subdirs=explore/"+key,"--mode=all","--report=all","--warnings=error",
        "--checks-as-errors=on",*config,*(["--limit-subp=silver.adb:63"] if key=="snapshot" else []),
        "-u","silver.adb","-j4"]
    assert set(files)=={"silver.spark","gnatprove.sarif","gnatprove.out","sessions"}
    doc=replay.parse(files["silver.spark"])
    assert doc["progress"]=="PROGRESS_PROOF" and doc["stop_reason"]=="STOP_REASON_NONE"
    assert not any(doc[k] for k in ("pragma_assume","skip_proof","skip_flow_proof"))
    assert set(doc["spark"].values())=={"all"}
    if key=="command":
        item,=doc["proof"]
        assert (item["rule"],item["file"],item["line"],item["col"])==("VC_ASSERT","silver.adb",587,12)
        assert len(item["check_tree"])==5 and all(set(b["proof_attempts"])=={"Z3"} for b in item["check_tree"])
    checks,notes=Counter(),Counter()
    for kind in ("flow","proof"):
        for r in doc[kind]:
            idx=" "+str(r["entity"])
            assert idx in doc["spark"]
            assert r["how_proved"]==("flow" if kind=="flow" else "prover")
            assert not {"justification","justified","suppressed","annot_kind","justif_msg"} & r.keys()
            owner=doc["entities"][idx]["name"]
            checks[r["rule"],owner,r["file"],r["line"],r["col"]]+=1
            if failed and r["rule"]=="VC_ASSERT" and (r["line"],r["col"])==(587,column):
                assert kind=="proof" and r["severity"]=="medium" and owner=="Silver.Compile"
                text="Valid_Command (Proof_Command)" if key=="driver" else "Valid_Command (Build_Command)"
                assert text in r["message"]["text"]
                tree=r["check_tree"]
                index=4 if key=="driver" else 3
                assert len(tree)==5 and all(not b["proof_attempts"] and not b["transformations"] for b in tree[:index])
                outcome="Step limit\nexceeded" if key=="driver" else "Timeout"
                assert {k:v["result"] for k,v in tree[index]["proof_attempts"].items()}=={
                    k:outcome for k in ("CVC5","Z3","altergo")}
                assert tree[index]["transformations"]["introduce_premises"][0]["proof_attempts"]["CVC5_CE"]["result"]=="Timeout"
                if key=="recheck":
                    assert tree[4]["proof_attempts"]["Z3"]["result"]=="Valid"
                continue
            assert r["severity"]=="info"
            if kind=="proof":
                assert r["check_tree"]
                for branch in r["check_tree"]:
                    assert not branch["transformations"]
                    assert any(p in ("CVC5","Z3","altergo","Trivial") and result["result"]=="Valid"
                               for p,result in branch["proof_attempts"].items())
    for r in doc["warn_error"]:
        if r["severity"]=="info":
            assert key in ("recheck","command") and (r["rule"],r["file"],r["line"],r["col"])==("error","silver.adb",37,14)
            assert r["message"]=={"arguments":["Failure"],"text":
                "local subprogram {0} only analyzed in the context of calls [info-unrolling-inlining]"}
            notes["info",r["file"],r["line"],r["col"]]+=1
            continue
        assert r["severity"]=="warning"
        site=r["rule"],r["file"],r["line"],r["col"]
        if r["rule"]=="error":
            assert big_integer_validity(*site,r["message"])
        else:
            assert r["rule"] in ("contracts-recursive","numeric-variant","operator-reassociation")
        notes[site]+=1
    sarif,=replay.parse(files["gnatprove.sarif"])["runs"]
    inv,=sarif["invocations"]
    assert inv["exitCode"]==(42 if failed else 0) and inv["executionSuccessful"] and inv["commandLine"].split()==opts
    actual,advisories=Counter(),Counter()
    for item in sarif["results"]:
        loc,=item["locations"]
        site=loc["physicalLocation"]
        pos=site["artifactLocation"]["uri"],site["region"]["startLine"],site["region"]["startColumn"]
        if failed and item["ruleId"]=="VC_ASSERT" and pos==("silver.adb",587,column):
            assert item["kind"]=="open" and item["level"]=="none" and not item.get("suppressions")
            entity,=loc["logicalLocations"]
            actual[item["ruleId"],entity["name"],*pos]+=1
        elif item["kind"]=="open":
            assert item["level"]=="warning"
            if item.get("suppressions"):
                assert item["ruleId"] in ("contracts-recursive","numeric-variant")
                assert item["suppressions"]==[{"kind":"external"}]
            advisories[item["ruleId"],*pos]+=1
        else:
            assert item["kind"]=="pass" and item["level"]=="none" and not item.get("suppressions")
            if "logicalLocations" not in loc:
                assert item["ruleId"]=="error" and pos==("silver.adb",37,14)
                assert item["message"]=={"arguments":["Failure"],"text":
                    "local subprogram {0} only analyzed in the context of calls [info-unrolling-inlining]"}
                advisories["info",*pos]+=1
                continue
            name,=loc["logicalLocations"]
            actual[item["ruleId"],name["name"],*pos]+=1
    assert checks==actual and notes==advisories
    flow,proof=len(doc["flow"]),len(doc["proof"])
    total,=[s.split() for s in files["gnatprove.out"].splitlines() if s.startswith("Total ")]
    assert (total[1],total[2],total[4])==tuple(map(str,(flow+proof,flow,proof-int(failed))))
    assert total[-2:]==(["1","(0%)"] if failed else [".","."])
    if key=="command":
        leaves={k:command_goals(s,k) for k,s in files["sessions"].items()}
    else:
        leaves={k:check_session(s,k,key if failed and k=="silver__compile" else None)
                for k,s in files["sessions"].items()}
    if key!="command":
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
    trials(data,show=True)
    assert set(data["proof"])==set(SCOPE)
    coverage(data)
    for k,f in data["proof"].items():
        cmd=data["stages"][k]["command"]
        counts=verify_unit(k,f,cmd)
        assert counts==EXPECTED_DRIVER[k]
        damaged=deepcopy(f)
        name="silver__compile" if k=="command" else "silver__same_source"
        damaged["sessions"][name]=damaged["sessions"][name].replace('proved="true"','proved="false"',1)
        reject(verify_unit,k,damaged,cmd)
    damaged=deepcopy(data)
    damaged["generated"]["command"]["silver__compile"][0]+=1
    reject(coverage,damaged)
    damaged=deepcopy(data)
    damaged["trials"]["candidate/later"]["snapshot"]=data["trials"]["candidate/edge"]["snapshot"]
    reject(trials,damaged)
    damaged=deepcopy(data)
    damaged["trials"]["candidate/later"]["opens"].pop()
    reject(trials,damaged)
    damaged=deepcopy(data)
    damaged["trials"]["fault/missing"]["log"]+="Executable: unexpected\n"
    reject(trials,damaged)
    damaged=deepcopy(data)
    path="$LAB/candidate/src/silver.adb"
    damaged["stages"]["recheck"]["inputs"][path]="0"*64
    with tempfile.TemporaryDirectory() as work:
        reject(check_sources,damaged,Path(work))
    damaged=deepcopy(data)
    del damaged["trials"]["candidate/later"]["sessions"]["main__update"]
    reject(trials,damaged)
    print("Three publications, four membership rejections, four failures without publication. Negative replay checks passed.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
