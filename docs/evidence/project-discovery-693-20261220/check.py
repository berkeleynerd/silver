"""Offline checks for the two #693 Linux trials. Run with assertions enabled."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import json
import lzma
import re
import tempfile

from trials import CASES, DIRECT, FRESH, HERE, LIBS, OLDER, ROOT, inputs
from collect import digest
from endpoints import _formula, _tokens
from limits import predict, template, SHAPES
import replay as prior

ARCHIVE = HERE / "records.json.xz"
OLD = OLDER / "records.json.xz"
EXPECTED = [(2348,141,1054), (867,74,302), (907,72,335), (875,68,335), (817,72,272)]


def discovery(row):
    streams = row["lookups"]
    trace = [p for p in row["trace"]["processes"] if p["name"] in ("gprbuild","gnatprove")]
    assert [p["name"] for p in streams] == ["gnatprove"] + ["gprbuild"]*4
    assert len({p["pid"] for p in streams}) == 5
    for i,(p,t,(n,missing,invalid)) in enumerate(zip(streams,trace,EXPECTED,strict=True)):
        assert p["name"] == t["name"] and p["executable"] == t["sha256"]
        events = p["events"]
        assert len(events) == n
        assert Counter(x[2] for x in events) == {
            "ok":n-missing-invalid, "ENOENT":missing, "EINVAL":invalid}
        main = [(op,out) for op,path,out in events if path == "$CASE/main.adb"]
        opened = [path for op,path,out in events if op=="openat" and out=="ok"]
        assert opened.count("$CASE/program.gpr") == 1
        absent = [path for op,path,out in events if out=="ENOENT" and
                  path.endswith((".cgpr","index-program.json"))]
        if i == 0:
            assert main == [("newfstatat","ok")]
            assert opened[-6:] == ["$CASE/"+key for key in sorted(LIBS)]
            assert Counter(Path(x).name for x in absent) == {
                ".gpr-file-index-program.json":2, "default.cgpr":2,"autoconf.cgpr":1}
            continue
        assert main == [("openat","ok")] and opened[-1] == "$CASE/main.adb"
        assert [Path(x).name for x in absent] == (
            ["default.cgpr"]*4 if i==4 else ["x86_64-linux.cgpr"]*2)
        db = p["files"]
        selected = [x for x in opened if x.endswith((".xml",".ent","/system.ali"))]
        assert set(db) == set(selected)
        assert len({x for x in selected if x.endswith(".ent")}) == 7
        assert len(selected) == (216 if i in (2,3) else 215)
        assert sum(db[k][0] for k in selected) == [0,1103330,1103662,1103724,1103330][i]
        assert Counter(Path(x).suffix for x in selected if "/share/gprconfig/" in x) == {
            ".xml":63,".ent":151}
        assert {Path(x).name for x in selected if x.endswith(".ali")} == {"system.ali"}
    return [(p["executable"],p["events"],p["files"]) for p in streams]


def templates(row):
    """Match every normalized configuration sample to its own traced descriptor."""
    expected, starts, _ = predict(row["host_len"], row["temp_len"], 7)
    assert (row["host_len"], row["case_len"]) == (96,132)
    configs = [p for p in row["trace"]["processes"] if p["name"]=="gprbuild"]
    result = []
    for p,sizes,shape in zip(configs,expected,SHAPES,strict=True):
        stats = p["stats"][1:-1]
        assert set(p["sample"]) == {name for name,_ in stats}
        assert len(p["sample"]) == shape[2]
        for (name,count), predicted in zip(stats,sizes,strict=True):
            text = p["sample"][name]["text"]
            assert name in text and text.count("$TEMP") == 1
            assert template(text) == shape[:2]
            assert count == predicted == (len(text.encode()) + row["temp_len"]-5
                                         + (row["host_len"]-5)*text.count("$HOST"))
            assert 'for Target use "x86_64-linux"' in text
            result.append(re.sub(r"GPR\.\d{7}/","GPR.PID/",text))
    return starts, result


def conditional_positions():
    """Enumerate substitutions in the fixed templates, without invoking any tool."""
    cases = Counter()
    for length in range(4,813):
        for digits in range(1,8):
            sizes, starts, _ = predict(96,length,digits)
            assert all(4096 <= n < 8192 for i,group in enumerate(sizes)
                       if i != 2 for n in group)
            assert sizes[2] == [7373 + length + digits]
            boundary = (length,digits) == (812,7)
            assert starts == [12288,12288,16384 if boundary else 12288,20480]
            cases[tuple(starts)] += 1
    assert sorted(cases.values()) == [1,5662]
    print(sum(cases.values()),"conditional combinations, largest prior extent",max(map(max,cases)))


def fresh(row, reference):
    sites = prior.verify_source("base",row)
    assert sites == [(8,18)] and prior.endpoints(row["files"],sites)==447
    prior.reports(row,sites)
    for name,text in row["files"].items():
        if name in ("b__main~1.adb","gnatprove.sarif","main~1.bexch"):
            continue  # Archived text has normalized paths.
        if name == "program.gpr":
            key = name
        elif name.endswith((".ali",".ads")):
            key = "obj/"+name
        elif name == "why3session.xml":
            key = "obj/gnatprove/main__update/"+name
        else:
            key = "obj/gnatprove/"+name
        assert row["manifest"][key] == [len(text.encode()),digest(text.encode())]
    starts, texts = templates(row)
    assert texts == reference
    # The old three-step task checker is specific to another source.
    stripped = {k:v for k,v in row.items() if k!="tasks"}
    assert prior.gpr(stripped)[0] == starts
    tasks = row["tasks"]
    assert {Path(json.loads(p["args"])[-1]).name for p in row["trace"]["processes"]
            if p["name"]=="cvc5"} == set(tasks)
    assert len(tasks) == 2 and {_tokens(s) for s in tasks.values()} == {
        _tokens(_formula(0,side).replace("line 62,", "line 5,")) for side in ("lower","upper")}
    prior.binder_inputs(row)
    return starts, discovery(row)


def direct(row, size, indexed):
    files, manifest = row["files"], row["manifest"]
    originals = inputs(size,indexed)
    assert set(k for k in manifest if "/" not in k) == set(originals)
    for name,data in originals.items():
        assert manifest[name] == [len(data),digest(data)]
        if name in files:
            assert files[name].encode() == data
    for name,argv in {
        "prove":["gnatprove",*prior.FLAGS],
        "build":["gprbuild","-P","$CASE/program.gpr","-p","-j1","-cargs:Ada","-gnatdM"],
        "execute":["$CASE/bin/main"]}.items():
        s = row["stats"][name]
        assert s["exit"] == 0 and s["guard"] is None and s["argv"] == argv
    assert not row["logs"]["execute"] and manifest["bin/main"][0] > 0
    assert "Bind\n" in row["logs"]["build"] and "Link\n" in row["logs"]["build"]
    assert "Success: all checks proved (67 checks)." in row["logs"]["prove"]
    stem = "main~1" if indexed else "main"
    reports = (prior.REPORTS-{"main~1.spark"}) | {stem+".spark"}
    assert {k for k in files if k.endswith(".spark")} == reports
    assert {k for k in manifest if k.endswith(".spark")} == {"obj/gnatprove/"+n for n in reports}
    for name in reports | {"gnatprove.out","main__update.gnat-json","why3session.xml"}:
        text = files[name].encode()
        key = ("main__update/" if name=="why3session.xml" else "")+name
        assert [len(text),digest(text)] == manifest["obj/gnatprove/"+key]
    with tempfile.TemporaryDirectory() as out:
        for name in reports | {"gnatprove.out","gnatprove.sarif"}:
            (Path(out)/name).write_text(files[name])
        stats = prior.audit_reports(Path(out),prior.UNITS,{"silver_output_libc","silver_runtime"},
            application_kind="assigned",application_functions=(),application_procedures={"Update":()},
            application_formals={"Update":(("X","in out"),)},indexed_main=indexed)
        assert (stats["units"],stats["flow_checks"],stats["proof_checks"]) == (5,19,48)
    sites = [(i,line.index("+")+1) for i,line in enumerate(files["main.adb"].splitlines(),1)
             if "+" in line]
    assert sites == [(67 if size==4097 else 1027,18)]
    assert prior.endpoints(files | {"main~1.spark":files[stem+".spark"]},sites) == 447
    sarif, = json.loads(files["gnatprove.sarif"])["runs"]
    inv, = sarif["invocations"]
    assert inv["executionSuccessful"] and inv["exitCode"]==0
    assert inv["commandLine"].split() == row["stats"]["prove"]["argv"]
    hits = [(r["ruleId"],r["kind"],l["physicalLocation"]["region"]["startLine"],
             l["physicalLocation"]["region"]["startColumn"]) for r in sarif["results"]
            for l in r.get("locations",[]) if l["physicalLocation"]["artifactLocation"]["uri"]=="main.adb"]
    assert hits == [("VC_RANGE_CHECK","pass",*sites[0])]
    return sites


def samples(data):
    paths = {False:set(), True:set()}
    for name,row in data["fresh"][1].items():
        by_pid = {p["pid"]:i for i,p in enumerate(row["lookups"])}
        observations = [s for s in data["samples"] if s["trial"]==name]
        positions = [by_pid[s["pid"]] for s in observations]
        assert positions == ([0,3,4] if name=="left" else [0,1,2,3,4])
        for s,i in zip(observations,positions,strict=True):
            assert s["name"]==row["lookups"][i]["name"] and s["temp"]==FRESH[name]
            assert s["affinity"]==[4,5,6,7]
            assert s["present"] == ["GPR_PROJECT_PATH","LD_LIBRARY_PATH"]
            assert (s["path_entries"],s["path_bytes"]) == ((21,1095) if i in (0,4) else (23,1391))
            paths[i in (0,4)].add(s["path"])
    assert len(data["samples"]) == 13
    assert len(paths[True]) == len(paths[False]) == 1 and paths[True] != paths[False]


def main():
    data = prior.parse(lzma.decompress(ARCHIVE.read_bytes()))
    old = prior.parse(lzma.decompress(OLD.read_bytes()))
    assert data["fresh"][0]["inputs"] == data["direct"][0]["inputs"]
    assert data["fresh"][0]["tools"] == data["direct"][0]["tools"] == old["matrix"][0]["tools"]
    for name,sha in data["fresh"][0]["inputs"].items():
        if name.startswith(("$REPO/","$HOST/src/","$HOST/scripts/")):
            assert digest((ROOT/name[6:]).read_bytes()) == sha
    assert data["fresh"][1].keys() == FRESH.keys() and data["direct"][1].keys()==DIRECT.keys()
    samples(data)
    conditional_positions()
    reference = templates(old["path811"][1]["three"])[1]
    paths = []
    for name,length in FRESH.items():
        row = data["fresh"][1][name]
        assert row["temp_len"]==length
        starts, events = fresh(row,reference)
        assert starts==[12288,12288,12288 if length==811 else 16384,20480]
        paths.append(events)
        assert row["manifest"]["bin/main"] == old["controls"][1]["base"]["manifest"]["bin/main"]
        print(name, length, starts, sum(len(e) for _,e,_ in events), "selected lookups")
    assert paths[0]==paths[1]==paths[2]
    over = old["matrix"][1]["over"]
    prior.verify_source("over",over)
    for name,(size,indexed) in DIRECT.items():
        row = data["direct"][1][name]
        if size==4097:
            assert row["files"]["main.adb"] == over["source"]
        sites = direct(row,size,indexed)
        print(name,size,sites,"19 flow, 48 proof, two valid Update leaves")
    for fault in ("changed lookup","wrong config","missing goal","changed original","missing unit"):
        row = deepcopy(data["fresh"][1]["left"])
        example = deepcopy(data["direct"][1]["default"])
        if fault=="changed lookup":
            event = next(e for e in row["lookups"][0]["events"] if e[1].endswith("default.cgpr"))
            event[2]="ok"
        elif fault=="wrong config":
            row["trace"]["processes"][1]["stats"][1][1] += 1
        elif fault=="missing goal":
            # Keep the manifest consistent so the session check has to notice.
            name = "why3session.xml"
            text, count = re.subn(r'<goal name="def&#39;vc\.1".*?</goal>', '',
                                  example["files"][name], flags=re.S)
            assert count == 1
            example["files"][name] = text
            example["manifest"]["obj/gnatprove/main__update/"+name] = [
                len(text.encode()),digest(text.encode())]
        elif fault=="changed original":
            example["files"]["main.adb"] = "!" + example["files"]["main.adb"][1:]
        else:
            del example["files"]["silver_runtime.spark"]
        try:
            assert fresh(row,reference)[1]==paths[0]
            direct(example,*DIRECT["default"])
        except AssertionError:
            print("Rejected",fault)
        else:
            raise AssertionError(fault)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
