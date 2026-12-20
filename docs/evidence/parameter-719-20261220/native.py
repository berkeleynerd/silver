"""Reproduce the focused private check and compare the retained production sites."""
from collections import Counter
import json
import lzma
from pathlib import Path
import shutil
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
PRIVATE=HERE.parent/"native-positions-708-20261220"
HISTORICAL=HERE.parent/"line-input-667-20261219/native.json"
PROBE=HERE.parent/"public-table-705-20261220/native/probe.gpr"
sys.path.insert(0,str(PRIVATE))
import audit
import collect
from refine import refine
from variant.prepare import prepare

TARGET="Silver_Output_Profile.Procedure_Parameter_Step"
UNIT="silver_output_profile.adb"
REPORT="silver_output_profile.spark"


def claims(doc, offset):
    entities=doc["entities"]
    idx,=[i for i in doc["spark"] if entities[i]["name"]==TARGET]
    assert doc["spark"][idx]=="all" and entities[idx]["sloc"]==[
        dict(file=UNIT,line=8994+offset,column=13)]
    sites=[]
    for section in ("flow","proof"):
        for row in doc[section]:
            if row["entity"]!=int(idx):
                continue
            assert row["severity"]=="info" and row["how_proved"]==("prover" if section=="proof" else "flow")
            assert not {"suppressed","justification","justified","justif_msg","annot_kind"} & row.keys()
            assert row["file"]==UNIT and 8994<=row["line"]-offset<=9034
            check=[]
            if section=="proof":
                assert row["check_file"]==UNIT
                check=[row["check_line"]-offset,row["check_col"]]
            sites.append([section,row["rule"],row["line"]-offset,row["col"],*check])
    deps={}
    for record in doc["assumptions"]:
        claim=record["claim"]
        if claim["arg"]!=int(idx):
            continue
        key=claim["predicate"]
        assert key not in deps
        deps[key]=sorted([a["predicate"],entities[" "+str(a["arg"])]["name"]]
                         for a in record["assumptions"])
    assert set(deps)=={"CLAIM_POST","CLAIM_AORTE"}
    assert Counter(x[1] for x in sites)=={
        "VC_PRECONDITION":15,"VC_RANGE_CHECK":4,"VC_POSTCONDITION":1,
        "SUBPROGRAM_TERMINATION":1,"GLOBAL_WRONG":1}
    return dict(sites=sorted(sites),dependencies=deps)


def pack(lab,registry):
    row=collect.journal(lab,registry,lab/"native.log",task="#719")
    reports=collect.reports(lab,lab/"native/obj/explore/parameter/gnatprove")
    archived=audit.parse(HISTORICAL.read_bytes())
    path=registry/archived["run"]/"proof-evidence"/REPORT
    assert collect.digest(path)==archived["reports_sha256"][REPORT]
    data=dict(run=row, private=reports, retained=claims(audit.parse(path.read_bytes()),0))
    raw=json.dumps(data,sort_keys=True).encode()
    assert b"/home/" not in raw
    return lzma.compress(raw)


def sources(tmp,inputs):
    path=tmp/"native"
    prepare(ROOT,path,False)
    refine(path/"src")
    shutil.copyfile(PROBE,path/"probe.gpr")
    archive=audit.parse(lzma.decompress((PRIVATE/"records.json.xz").read_bytes()))
    for source in (path/"src").iterdir():
        sha=collect.digest(source)
        assert inputs["$LAB/native/src/"+source.name]==sha
        assert archive["runs"]["refined"]["inputs"]["$LAB/refined/src/"+source.name]==sha
    for name,sha in inputs.items():
        if name.startswith("$LAB/tree/"):
            assert collect.digest(ROOT/name.removeprefix("$LAB/tree/"))==sha
        elif name.startswith("$LAB/"):
            assert collect.digest(tmp/name.removeprefix("$LAB/"))==sha
        elif name.startswith("$HOST/scripts/"):
            assert collect.digest(ROOT/name.removeprefix("$HOST/"))==sha
        else:
            assert name.startswith(("$HOST/.","/usr/bin/"))
    original=(ROOT/"src"/UNIT).read_text().splitlines()[8993:9034]
    private=(path/"src"/UNIT).read_text().splitlines()[8994:9035]
    assert "\n".join(original).count("Max_Source_Length")==1
    assert "\n".join(private)=="\n".join(original).replace("Max_Source_Length","Fixture_Max_Length")


def check(data):
    row=data["run"]
    assert row["affinity"]==[4,5,6,7] and row["workers"]==4 and row["outcome"]=="success"
    cmd=row["command"]
    assert cmd[cmd.index("gnatprove"):]==[
        "gnatprove","-P","$LAB/native/probe.gpr","-XSILVER_HOST=linux-x86_64",
        "--subdirs=explore/parameter","--mode=all","--report=all","--warnings=error",
        "--checks-as-errors=on","--level=2","--prover=cvc5,z3,altergo","--timeout=60",
        "--memlimit=4000","--limit-subp=silver_output_profile.adb:9008","-u",UNIT,"-j4"]
    with tempfile.TemporaryDirectory() as tmp:
        sources(Path(tmp),row["inputs"])
    files=data["private"]
    assert set(files)=={REPORT,"gnatprove.out","gnatprove.sarif","sessions"}
    assert set(files["sessions"])=={TARGET.lower().replace(".","__")}
    names,stats=audit.reports(files,cmd)
    assert names=={TARGET} and stats==(2,20,118,1,120,131)
    assert len(row["inputs"])==50
    result=claims(audit.parse(files[REPORT]),1)
    assert result==data["retained"]
    deps=result["dependencies"]
    assert deps["CLAIM_POST"]==deps["CLAIM_AORTE"]
    assert Counter(k for k,_ in deps["CLAIM_POST"])=={"CLAIM_POST":4,"CLAIM_EFFECTS":9,"CLAIM_AORTE":9}
    assert {n for k,n in deps["CLAIM_POST"] if k=="CLAIM_POST"}=={
        "Silver_Output_Profile."+s for s in ("Formal_Type_At","Name_After","Skip_At","Take_Token")}
    print(row["run"],row["seconds"],row["tool_seconds"],len(row["inputs"]),stats)
    print("Direct claims", {k:len(v) for k,v in result["dependencies"].items()})


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if len(sys.argv)>1:
        lab,registry,target=map(Path,sys.argv[1:])
        raw=pack(lab,registry)
        check(audit.parse(lzma.decompress(raw)))
        target.write_bytes(raw)
    else:
        check(audit.parse(lzma.decompress((HERE/"native.json.xz").read_bytes())))
