"""Recheck the three Silver builds separately from the experimental GPR runs."""
import json
import lzma
from pathlib import Path
import re
import sys
import tempfile
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[2]), str(HERE/"paired")]
from tests.test_library_packages import audit_package
from collision import application
from endpoint.bind import N, originals

ARCHIVE = HERE/"applications.json.xz"
COMMAND = ("gnatprove -P $CASE/program.gpr -U --mode=all --report=all --warnings=continue "
           "--checks-as-errors=on --level=2 --prover=cvc5,z3,altergo --steps=100000 "
           "--timeout=0 --memlimit=1000 -j1 --no-loop-unrolling --no-inlining")
CASES = {"close": application(False), "wide": application(True), "state": originals()}


def collect(log, inputs):
    text = Path(log).read_text()
    exe = Path(re.search(r"^Executable: (.+)$", text, re.M)[1]).resolve()
    work = exe.parent.parent
    reports = work/"obj/gnatprove"
    assert all((work/n).read_bytes() == b for n,b in inputs.items())
    files = [*reports.glob("*.spark"), reports/"gnatprove.sarif", reports/"gnatprove.out",
             reports/"p__update/why3session.xml", work/"program.gpr"]
    data = {f.name: f.read_text().replace(str(work), "$CASE") for f in files}
    data.update({n:b.decode("ascii") for n,b in inputs.items()})
    # Omit the runner's local paths. Include only output from the compiler.
    data["compile.log"] = text[text.index("Accepted: silver."):].replace(str(work), "$CASE")
    assert all("/home/" not in value and "/tmp/" not in value for value in data.values())
    return data


def check(name, data, paired):
    state = name == "state"
    inputs = CASES[name]
    assert all(data[n].encode() == b for n,b in inputs.items())
    cells = tuple(f"S{i}" for i in range(1,N+1)) if state else ()
    pkg = dict(name="P", functions=(), procedures={"Update": ()},
               formals={"Update": (("X", "in out"),)}, assigned=True,
               states=cells, writes={"Update": cells})
    with tempfile.TemporaryDirectory() as dest:
        for f,text in data.items():
            assert f == Path(f).name
            if f.endswith((".spark", ".sarif", ".out")):
                (Path(dest)/f).write_text(text)
                if not state and f.endswith(".spark"):
                    assert text == paired[name]["silver-"+f]
        stats = audit_package(Path(dest), "p", "assigned", pkg)
    assert (stats["units"], stats["flow_checks"], stats["proof_checks"],
            stats["assignment_advisories"]) == (6, 19, 48 if state else 49, int(state))
    assert f"Success: all checks proved ({67 if state else 68} checks)." in data["compile.log"]
    run, = json.loads(data["gnatprove.sarif"])["runs"]
    invocation, = run["invocations"]
    assert invocation["commandLine"] == COMMAND
    sites = [(i,j+1) for i,line in enumerate(inputs["p.adb"].splitlines(),1)
             for j,b in enumerate(line) if b == ord("+")]
    checks = json.loads(data["p~1.spark"])["proof"]
    assert sorted((q["check_line"], q["check_col"]) for q in checks) == sites
    attempts = []
    for q in checks:
        assert q["check_file"] == "p.adb" and q["rule"] == "VC_RANGE_CHECK"
        assert len(q["check_tree"]) == 2
        for leaf in q["check_tree"]:
            attempts.append({k:v["result"].replace("\n", " ")
                             for k,v in leaf["proof_attempts"].items()})
    tree = ET.fromstring(data["why3session.xml"])
    provers = {p.get("id"):p.get("name") for p in tree.findall("prover")}
    assert [p.get("name") for p in tree.findall("file/path")] == ["..","p__update.gnat-json"]
    split, = tree.findall("file/theory/goal/transf")
    assert split.get("name") == "split_goal_wp_conj"
    goals = split.findall("goal")
    assert [g.get("name") for g in goals] == [f"def'vc.{i}" for i in range(len(attempts))]
    ordinary = {"CVC5": "Valid"}
    retry = {"CVC5": "Step limit exceeded", "Z3": "Valid"}
    expected = [retry, ordinary] if state else [ordinary]*4
    assert attempts == expected[::-1]  # Report and session use opposite order in State.
    for goal, want in zip(goals, expected, strict=True):
        assert goal.get("proved") == "true"
        results = [(provers[p.get("prover")], p.find("result").get("status"))
                   for p in goal.findall("proof")]
        assert results == [(k,"valid" if v == "Valid" else "steplimitexceeded")
                           for k,v in want.items()]
    print(name, sum(map(len, inputs.values())), "bytes", sites, stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if len(sys.argv) == 1:
        pair_path = HERE/"paired/records.json.xz"
        records = json.loads(lzma.decompress(ARCHIVE.read_bytes()))
    else:
        # Supply three compile logs, the matching paired archive and a new archive path.
        pair_path = Path(sys.argv[-2])
        records = {k:collect(log, v) for (k,v),log in zip(CASES.items(), sys.argv[1:-2], strict=True)}
    paired = json.loads(lzma.decompress(pair_path.read_bytes()))["collision"]
    assert records.keys() == CASES.keys()
    for key in CASES:
        check(key, records[key], paired)
    if len(sys.argv) > 1:
        with Path(sys.argv[-1]).open("xb") as out:
            out.write(lzma.compress(json.dumps(records, sort_keys=True).encode()))
