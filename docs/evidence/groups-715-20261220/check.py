"""Check all original trials, selected contracts, sources and Lean receipt offline."""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import lzma
from pathlib import Path
import tempfile

import lean
from copies import HERE, ROOT, prepare
from nested import nested
from observe import fixtures
from pack import BUILDS, TESTS, FOCUS, collect
import audit  # #708's report, SARIF and Why3 checks

# Three scripts in the configured d34b71aa4a runner differ. They are
# host inputs, not the private source or the independent report reader.
RUNNER = {
    "bootstrap.py":"415b31960868345b9e81cba9e9ef4cc84c25b9904e707328eefa31d46e9ab3da",
    "check_evidence.py":"617c7a79d30626fff3ada063e510a3d0776dcc9b543ec9ceadaca5c62e0ef7ea",
    "check_lean.py":"58fef394bca6327a1384b9bdd137bd1319991d68912a160dd60dd2851eb5ff98",
}
SCALAR="silver_scalar_expressions.adb"
OUTPUT="silver_output_profile.adb"
FAILURE = {
    "run": (4097,SCALAR,249), "leading": (4097,OUTPUT,821), "nested": (4097,OUTPUT,823),
    "mixed": (4097,OUTPUT,821), "integer": (4098,SCALAR,249), "relation": (4098,OUTPUT,821),
    "string": (4098,OUTPUT,2635), "call": (4098,OUTPUT,2635), "after-add": (4097,OUTPUT,823),
}


EXPECTED={
    "model": (2, 10, 26, 1, 28, 12),
    "openings": (2, 19, 59, 1, 66, 12),
    "mark": (3, 35, 104, 1, 118, 131),
    "markmodel": (2, 6, 16, 1, 17, 131),
    "groups": (2, 15, 50, 1, 57, 131),
    "expression": (2, 23, 82, 1, 96, 131),
    "group": (2, 14, 80, 1, 84, 131),
    "relation": (6, 33, 169, 1, 170, 131),
    "tail": (2, 15, 82, 1, 87, 131),
    "at": (2, 39, 247, 1, 267, 131),
    "indexed": (7, 36, 157, 1, 168, 131),
    "call": (3, 29, 149, 1, 158, 131),
}


def observations(data):
    assert set(data)==set(TESTS)
    errors = Counter()
    calls = mains = accepted = rows = 0
    for key,generate in zip(TESTS,(fixtures,nested),strict=True):
        for record,(label,n,mode,text) in zip(data[key],generate(),strict=True):
            rows += 1
            assert len(text) <= 4265
            balanced = label.endswith("-balanced")
            good = mode=="main" and (balanced or n==0)
            result = f"run {n+1} {n}" if mode=="run" else str(good).upper()
            expected = dict(before=result,after=result)
            if mode=="main" or len(text)<=4096:
                expected["control"] = result if len(text)<=4096 else "FALSE"
            if not balanced:
                low,unit,line = FAILURE[label]
                if n>=low:
                    expected["before"]=f"raised {unit}:{line} range check failed"
                    errors[line]+=1
                    mains+=int(mode=="main")
            calls+=len(expected)
            accepted+=int(good)
            assert record==[label,n,mode,len(text),sha256(text.encode("ascii")).hexdigest(),expected],label
    assert (rows,calls,mains,accepted)==(78,218,19,15)
    assert errors=={249:8,821:11,823:7,2635:8}
    print(rows,"comparisons,",calls,"calls,",errors.total(),"original failures,",mains,"in Main")


def inputs(k, rec, root):
    hands = [4,5,6,7] if k in (*BUILDS,"test") else [0,1] if k=="lean" else [2,3]
    assert rec["outcome"]=="success" and rec["affinity"]==hands and rec["workers"]==len(hands)
    paths=rec["inputs"]
    count = 57 if k in BUILDS else {"test":18,"nested":19,"lean":60}.get(k,50)
    assert len(paths)==count
    if k not in TESTS:
        folder=root/k
        prepare(folder,k if k in BUILDS else "after",k in BUILDS)
        for file in (folder/"src").iterdir():
            assert paths[f"$LAB/{k}/src/{file.name}"]==collect.digest(file)
    for path,digest in paths.items():
        if path.startswith("$HOST/scripts/"):
            f=ROOT/path.removeprefix("$HOST/")
            if hands==[2,3] and f.name in RUNNER:
                assert digest==RUNNER[f.name]
            else:
                assert collect.digest(f)==digest, path
        elif path.startswith("$LAB/tree/"):
            assert collect.digest(ROOT/path.removeprefix("$LAB/tree/"))==digest,path
        elif path.startswith("$LAB/") and "/bin/" not in path:
            assert collect.digest(root/path.removeprefix("$LAB/"))==digest,path
        else:
            assert path.startswith(("$HOST/.","/usr/bin/","$SHARED/")) or k in TESTS and path.endswith("/bin/openings")
    cmd=rec["command"]
    args=cmd[cmd.index("--")+1:]
    if k in BUILDS:
        assert args==["gprbuild","-P",f"$LAB/{k}/harness.gpr","-p","-XSILVER_HOST=linux-x86_64","openings.adb","-j4"]
    elif k in FOCUS:
        unit=SCALAR if k in ("model","openings") else OUTPUT
        assert args==["gnatprove","-P",f"$LAB/{k}/probe.gpr","-XSILVER_HOST=linux-x86_64",
                      "--subdirs=explore/groups","--mode=all","--report=all","--warnings=error",
                      "--checks-as-errors=on","--level=2","--prover=cvc5,z3,altergo","--timeout=60",
                      "--memlimit=4000",f"--limit-subp={unit}:{FOCUS[k][1]}","-u",unit,"-j2"]
    else:
        script={"test":"observe","nested":"nested","lean":"lean"}[k]
        assert args[:3]==["python3","-B","$LAB/tree/"+str((HERE/(script+".py")).relative_to(ROOT))]
        if k in TESTS:
            assert args[3:]==["$LAB",f"$LAB/{k}/results.json"]


def selected(key,files,command):
    prefix = "Silver_Scalar_Expressions" if key in ("model","openings") else "Silver_Output_Profile"
    name = FOCUS[key][0]
    assert set(files)=={prefix.lower()+".spark","gnatprove.sarif","gnatprove.out","sessions"}
    assert set(files["sessions"])=={prefix.lower()+"__"+name.lower()}
    names,stats=audit.reports(files,command)
    assert names=={prefix+"."+name}
    return stats


def lean_check(folder,lines):
    (folder/"Silver").mkdir()
    lean.generate(folder)
    stripped = [x.strip() for x in lines if x.strip()]
    assert stripped[0]=="Matched retained import directory 20261220T034341-9dab65802cda"
    assert stripped[1].startswith("Lean (version 4.34.1,")
    for i,name in enumerate(("OpeningBytes715","OpeningProof715","AxiomAudit"),2):
        source=(ROOT/"proof" if name=="AxiomAudit" else folder)/"Silver"/(name+".lean")
        assert stripped[i]==name+" "+collect.digest(source)
    modules=stripped[5:-1]
    assert len(modules)==len(set(modules))==103 and all(m.startswith("SILVER_MODULE Silver.") for m in modules)
    for name in ("OpeningBytes715","OpeningProof715","AxiomAudit"):
        assert "SILVER_MODULE Silver."+name in modules
    assert stripped[-1]=="Silver axiom audit passed: 17338 declarations; foundations: [propext, Classical.choice, Quot.sound]"
    print(len(modules),"modules.",stripped[-1])


def reject(function,*args):
    try:
        function(*args)
    except AssertionError:
        return
    raise RuntimeError("Mutation was accepted")


def check(data):
    runs=data["runs"]
    assert set(runs)=={*BUILDS,*TESTS,*FOCUS,"lean"}
    assert len({row["run"] for row in runs.values()})==len(runs)
    assert set(data["proof"])==set(FOCUS)
    with tempfile.TemporaryDirectory() as work:
        root=Path(work)
        for key,r in runs.items():
            assert r["tools"]==runs["model"]["tools"]
            inputs(key,r,root)
        lean_check(root/"lean",data["lean"])
    for b in BUILDS:
        name=f"$LAB/{b}/bin/openings"
        assert runs["test"]["inputs"][name]==runs["nested"]["inputs"][name]
    observations(data["results"])
    counts={}
    for key,files in data["proof"].items():
        cmd=runs[key]["command"]
        counts[key]=selected(key,files,cmd)
        bad=deepcopy(files)
        name,=bad["sessions"]
        bad["sessions"][name]=bad["sessions"][name].replace('proved="true"','proved="false"',1)
        reject(selected,key,bad,cmd)
    print(counts)
    print("Totals",tuple(map(sum,zip(*counts.values(),strict=True))))
    assert counts==EXPECTED
    bad=deepcopy(data["results"])
    bad["nested"][-1][-1]["after"]="TRUE"
    reject(observations,bad)
    print("Corrupted proof flags and an incorrect acceptance were rejected.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(audit.parse(lzma.decompress((HERE/"records.json.xz").read_bytes())))
