"""Recheck the retained #689 observations offline. Requires Python with assertions."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import json
import lzma
import re
import sys
import tempfile
import xml.etree.ElementTree as ET

from collect import LIBS, ROOT, RUNS, digest
from discovery.check import extent, first_failure
from endpoints import challenges, check_tasks
from family import CASES, source

sys.path.insert(0, str(ROOT))
from scripts.check_evidence import audit_reports

ARCHIVE = Path(__file__).with_name("records.json.xz")
ORDER = ("data_representation", "phase1", "translate", "native")
FLAGS = ("-P $CASE/program.gpr -U --mode=all --report=all --warnings=continue "
         "--checks-as-errors=on --level=2 --prover=cvc5,z3,altergo --steps=100000 "
         "--timeout=0 --memlimit=1000 -j1 --no-loop-unrolling --no-inlining").split()
UNITS = {"main", "silver_arguments", "silver_io", "silver_output_libc", "silver_runtime"}
REPORTS = {("main~1" if n == "main" else n)+".spark" for n in UNITS}


def unique(items):
    result = dict(items)
    assert len(result) == len(items)
    return result


def parse(s):
    return json.loads(s, object_pairs_hook=unique)


def verify_source(case, row):
    expected = source(3, 4096) if case == "three" else CASES[case]
    assert row["source"].encode() == expected
    if case in ("unsafe", "over"):
        assert row["stats"]["exit"] == 2 and row["stats"]["guard"] is None
        assert row["log"] == "Rejected: source is outside the Silver catalogue.\n"
        assert "files" not in row and "execute" not in row
        return []
    assert row["stats"]["exit"] == row["execute"] == 0 and row["stats"]["guard"] is None
    m, files = row["manifest"], row["files"]
    assert m["main.adb"] == [len(expected), digest(expected)]
    assert files["program.gpr"].encode() == (ARCHIVE.parent.parent /
        "indexed-main-20261018/programs/argument/program.gpr").read_bytes()
    assert {n for n in m if "/" not in n} == LIBS | {"main.adb", "program.gpr"}
    for name in LIBS:
        data = (ROOT/"src"/name).read_bytes()
        assert m[name] == [len(data), digest(data)]
    assert "Bind\n" in row["log"] and "Link\n" in row["log"]
    assert "Executable: $CASE/bin/main\n" in row["log"]
    assert m["bin/main"][0] > 0
    native = files["main~1.ali"]
    assert "A -gnatdM\n" in native and "A -gnateI1\n" in native
    assert len(re.findall("^D ", native, re.M)) == 28
    assert re.search(r"^D main.adb\s+\d{14} [a-f0-9]{8} main%b$", native, re.M)
    for obj in ("main~1.o", "silver_io.o", "silver_output_libc.o", "b__main~1.o"):
        assert m["obj/"+obj][0] and obj in files["main~1.bexch"]
    return [(i, line.index("+")+1) for i,line in enumerate(row["source"].splitlines(), 1)
            if "+" in line]


def endpoints(files, sites):
    rep = parse(files["main~1.spark"])
    assert not rep["flow"] and len(rep["proof"]) == len(sites)
    update, = [k for k,v in rep["entities"].items() if v["name"] == "Main.Update"]
    assert rep["entities"][update]["sloc"] == [
        dict(file="main.adb", line=sites[0][0]-3, column=14)]
    labels = []
    for i,(q,(line,col)) in enumerate(zip(rep["proof"], sites, strict=True)):
        assert q["check_file"] == q["file"] == "main.adb"
        assert q["check_line"] == q["line"] == line and q["col"] == q["check_col"] == col
        assert q["rule"] == "VC_RANGE_CHECK" and q["entity"] == int(update)
        assert q["msg_id"] == i and q["severity"] == "info" and q["how_proved"] == "prover"
        labels.append(f"GP_Check:{i}:VC_RANGE_CHECK:main.adb:{line}:{col}")
        assert len(q["check_tree"]) == 2 and q["stats"]["CVC5"]["count"] == 2
        for leaf in q["check_tree"]:
            tries = leaf["proof_attempts"]
            assert not leaf["transformations"] and list(tries) == ["CVC5"]
            assert tries["CVC5"]["result"] == "Valid"
    model = files["main__update.gnat-json"]
    parse(model)
    assert re.findall(r'GP_Check:[^"]+', model) == labels
    ids = [int(i) for i in re.findall(r'\["W_\w+", (\d+),', model)]
    assert ids == list(range(1, 348 + len(sites)*100))
    session = ET.fromstring(files["why3session.xml"])
    prover, = session.findall("prover")
    assert (prover.get("name"), prover.get("steplimit"), prover.get("memlimit")) == (
        "CVC5", "3515000", "1000")
    assert [p.get("name") for p in session.findall("file/path")] == [
        "..", "main__update.gnat-json"]
    split, = session.findall("file/theory/goal/transf")
    assert split.get("name") == "split_goal_wp_conj" and split.get("proved") == "true"
    goals = split.findall("goal")
    assert [g.get("name") for g in goals] == [f"def'vc.{i}" for i in range(2*len(sites))]
    for g in goals:
        proof, = g.findall("proof")
        result, = proof.findall("result")
        assert proof.get("prover") == prover.get("id") and g.get("proved") == "true"
        assert result.get("status") == "valid" and 0 < int(result.get("steps")) <= 3515000
    return len(ids)


def reports(row, sites):
    files = row["files"]
    assert {n for n in files if n.endswith(".spark")} == REPORTS
    assert {n for n in row["manifest"] if n.endswith(".spark")} == {
        "obj/gnatprove/"+n for n in REPORTS}
    with tempfile.TemporaryDirectory() as path:
        for name in REPORTS | {"gnatprove.out", "gnatprove.sarif"}:
            (Path(path)/name).write_text(files[name])
        stats = audit_reports(Path(path), UNITS, {"silver_output_libc","silver_runtime"},
                              application_kind="assigned", application_functions=(),
                              application_procedures={"Update": ()},
                              application_formals={"Update": (("X","in out"),)}, indexed_main=True)
    assert (stats["units"], stats["flow_checks"], stats["proof_checks"]) == (5, 19, 47+len(sites))
    assert f"Success: all checks proved ({66+len(sites)} checks)." in row["log"]
    sarif, = parse(files["gnatprove.sarif"])["runs"]
    inv, = sarif["invocations"]
    assert inv["executionSuccessful"] and inv["exitCode"] == 0
    assert inv["commandLine"].split() == ["gnatprove", *FLAGS]
    found = []
    for x in sarif["results"]:
        for loc in x.get("locations", []):
            physical = loc["physicalLocation"]
            if physical["artifactLocation"]["uri"] == "main.adb":
                assert x["ruleId"] == "VC_RANGE_CHECK" and x["kind"] == "pass"
                r = physical["region"]
                found.append((r["startLine"], r["startColumn"]))
    assert sorted(found) == sites


def gpr(row):
    trace = row["trace"]
    def selected(name):
        return [p for p in trace["processes"] if p["name"] == name]
    parent, = selected("gnatprove")
    assert parse(parent["args"])[1:] == FLAGS
    assert sorted(x for x in parent["reads"] if x.endswith((".ads", ".adb"))) == sorted(
        "$CASE/"+n for n in LIBS)
    starts, templates = [], []
    for phase,p in zip(ORDER, selected("gprbuild"), strict=True):
        args = parse(p["args"])[1:]
        if phase == "native":
            assert args == ["-P","$CASE/program.gpr","-p","-j1","-cargs:Ada","-gnatdM"]
        else:
            assert "--target=x86_64-linux" in args
            assert args[0] == "--subdirs=gnatprove/"+("" if phase == "translate" else phase)
        reads = [x for x in p["reads"] if x.endswith((".gpr",".cgpr",".TMP",".ads",".adb"))]
        assert reads[0] == "$CASE/program.gpr" and reads[-1] == "$CASE/main.adb"
        temps = reads[1:-1]
        assert len(set(temps)) == len(temps) == (2 if phase == "native" else 1)
        assert all(t.endswith(".TMP") for t in temps)
        if not p["stats"]:
            assert len(row["source"]) == 284
            continue
        assert [n for n,_ in p["stats"]] == reads
        sizes = [v for _,v in p["stats"]]
        # Observed templates have one temporary directory and seven PID digits.
        base = dict(zip(ORDER, (7060,7320,7384,7098)))[phase]
        assert sizes == [541] + [base + row["temp_len"]-4]*len(temps) + [len(row["source"])]
        start = sum(map(extent, sizes[:-1]))
        assert first_failure(start, sizes[-1]) is None
        starts.append(start)
        if "tasks" in row:
            assert set(temps) == set(p["sample"])
            for path in temps:
                text = p["sample"][path]["text"]
                assert text.count("$TEMP") == 1 and path in text
                size = len(text.encode()) + (row["temp_len"]-5) + (row["host_len"]-5)*text.count("$HOST")
                assert size == sizes[1] and 'for Target use "x86_64-linux"' in text
                templates.append(re.sub(r"GPR\.\d{7}/", "GPR.PID/", text))
    for name,num in (("gnat1",28), ("gnat2why",17)):
        procs = selected(name)
        assert len(procs) == 2
        for p in procs:
            assert "$CASE/main.adb" in p["reads"] and "-gnateI1" in parse(p["args"])
            assert len({n for n in p["reads"] if n.endswith((".adb",".ads"))}) == num
    assert len({x for x in selected("gnat2why")[1]["reads"] if x.endswith(".ali")}) == 83
    assert len(selected("gnatwhy3")) == 2
    for p in selected("gnatwhy3"):
        assert p["reads"] == ["$CASE/obj/gnatprove/main__update.gnat-json"]
    reporter, = selected("spark_report")
    assert {Path(x).name for x in reporter["reads"] if x.endswith(".spark")} == REPORTS
    binder, = selected("gnatbind")
    assert len({x for x in binder["reads"] if x.endswith(".ali")}) == 83
    ld, = selected("ld")
    assert {"main~1.o", "b__main~1.o", "silver_output_libc.o", "silver_io.o", "libgnat.a"} <= {
        Path(x).name for x in ld["reads"]}
    dispatch = []
    for p in selected("cvc5"):
        argv = parse(p["args"])
        assert argv[:-1] == ["cvc5", "--rlimit=3515000", "--prenex-quant=none", "--stats-internal"]
        assert p["reads"] == [argv[-1]]
        dispatch.append(Path(argv[-1]).name)
    assert len(dispatch) == len(set(dispatch)) == 2*row["source"].count("+")
    if "tasks" in row:
        assert set(dispatch) == row["tasks"].keys()
        check_tasks(row["tasks"])
    return starts, templates


def binder_inputs(row):
    """Compare the sampled mapping with the path passed to GNATbind."""
    procs = row["trace"]["processes"]
    native, = [p for p in procs if "mapping" in p]
    binder, = [p for p in procs if p["name"] == "gnatbind"]
    linker, = [p for p in procs if p["name"] == "ld"]
    m = native["mapping"]
    path = native["stats"][1][0].replace("000001.TMP", "000005.TMP")
    assert m["path"] == path and m["length"] == row["temp_len"] + 33
    assert m["text"].splitlines() == [
        "silver_output_libc%s", "silver_output_libc.ali", "$CASE/obj/silver_output_libc.ali",
        "silver_io%b", "silver_io.ali", "$CASE/obj/silver_io.ali"]
    arg, = [s[3:] for s in parse(binder["args"]) if s.startswith("-F=")]
    warnings = re.findall(r'^warning: could not locate mapping file "(.*)"$', row["log"], re.M)
    opened = [f for f in binder["reads"] if f.endswith("GNAT-TEMP-000005.TMP")]
    if m["length"] > 1000:
        assert arg == m["tail"] == "p" * (row["temp_len"] - 1000) + path[5:]
        assert len(arg) == m["length"] - 1000
        assert not opened and warnings == [arg]
        assert binder["missing_mapping"] == ["$CASE/obj/" + arg]
    else:
        assert arg == path and opened == [path] and not m["tail"]
        assert not warnings and not binder["missing_mapping"]
    return ([s for s in binder["reads"] if s.endswith(".ali")],
            [s for s in linker["reads"] if s.endswith(".o")],
            row["manifest"]["obj/b__main~1.o"], row["manifest"]["bin/main"])


def verify(group, name, row):
    sites = verify_source(name, row)
    if not sites:
        print(name, "rejected")
        return []
    count = endpoints(row["files"], sites)
    reports(row, sites)
    assert ("tasks" in row) == (name == "three")
    assert ("trace" in row) == (name not in ("below", "twice"))
    starts, templates = gpr(row) if "trace" in row else ([], [])
    for key,text in row["files"].items():
        if key in ("b__main~1.adb","gnatprove.sarif","main~1.bexch"):
            continue  # paths replaced in the archive
        path = key if key=="program.gpr" else ("obj/" if key.endswith((".ali",".ads")) else
            "obj/gnatprove/main__update/" if key=="why3session.xml" else "obj/gnatprove/")+key
        assert row["manifest"][path] == [len(text.encode()),digest(text.encode())], key
    print(group, name, len(row["source"]), "bytes", sites, count, "Why nodes", starts)
    return templates


def negative(row):
    for fault in ("changed original", "missing endpoint", "repeated goal", "wrong source line",
                  "lost report", "missing configuration", "wrong configuration length"):
        copy = deepcopy(row)
        f = copy["files"]
        if fault == "changed original":
            copy["source"] = "\t"+copy["source"][1:]
        elif fault == "missing endpoint":
            report = parse(f["main~1.spark"])
            report["proof"][0]["check_tree"].pop()
            f["main~1.spark"] = json.dumps(report)
        elif fault == "repeated goal":
            f["why3session.xml"] = f["why3session.xml"].replace("vc.1", "vc.0")
        elif fault == "wrong source line":
            model = "main__update.gnat-json"
            f[model] = f[model].replace("main.adb:65:18","main.adb:66:18")
        elif fault == "lost report":
            del f["silver_runtime.spark"]
        else:
            native = [p for p in copy["trace"]["processes"] if p["name"] == "gprbuild"][-1]
            if fault == "missing configuration":
                native["stats"].pop(1)
            else:
                native["stats"][1][1] -= 1
        try:
            sites = verify_source("three",copy)
            endpoints(f,sites)
            if fault == "lost report":
                reports(copy,sites)
            gpr(copy)
        except AssertionError:
            print("Rejected",fault)
        else:
            raise AssertionError(fault)
    print("Rejected solver mutations", len(challenges(row["tasks"])))


def main():
    data = parse(lzma.decompress(ARCHIVE.read_bytes()))
    assert data.keys() == RUNS.keys()
    templates = []
    for group,(rev,names) in RUNS.items():
        meta, rows = data[group]
        assert meta["revision"] == rev and set(rows) == set(names)
        for name in names:
            current = verify(group,name,rows[name])
            if current:
                templates.append(current)
    assert len(templates) == 5 and all(x == templates[0] for x in templates)
    # The same ALI checksum, Why translation and object cannot identify the input.
    below, edge = (data["matrix"][1][key] for key in ("below","edge"))
    assert below["source"] != edge["source"]
    checksum = r"^D main.adb\s+\d{14} ([a-f0-9]{8}) main%b$"
    assert {re.search(checksum, r["files"]["main~1.ali"], re.M)[1]
            for r in (below,edge)} == {"93711b32"}
    assert below["files"]["main__update.gnat-json"] == edge["files"]["main__update.gnat-json"]
    assert below["manifest"]["obj/main~1.o"] == edge["manifest"]["obj/main~1.o"]
    same = [data[g][1]["three"] for g in ("isolated","path811","path812","path1097","path1098")]
    assert [r["temp_len"] for r in same] == [81,811,812,1097,1098]
    assert len({r["files"]["main__update.gnat-json"] for r in same}) == 1
    assert len({tuple(r["manifest"]["obj/main~1.o"]) for r in same}) == 1
    assert len({tuple(sorted(r["tasks"].values())) for r in same}) == 1
    bindings = [binder_inputs(r) for r in same]
    assert all(x == bindings[0] for x in bindings)
    missing = deepcopy(same[-1])
    missing["log"] = ""
    try:
        binder_inputs(missing)
    except AssertionError:
        print("Rejected lost mapping warning")
    else:
        raise AssertionError("missing binder diagnostic")
    starts = [gpr(r)[0] for r in same]
    assert starts[1][2] == 12288 and starts[2][2] == 16384
    assert starts[3][3] == 20480 and starts[4][3] == 28672
    witness = 2147459071
    assert first_failure(starts[3][3],witness) is None
    assert first_failure(starts[4][3],witness) == 478
    assert first_failure(starts[4][3],2147450879) is None
    assert first_failure(starts[4][3],2147450880) == 655
    negative(same[-1])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
