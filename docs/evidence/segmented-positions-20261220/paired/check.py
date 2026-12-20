"""Audit exact site identities, fresh proof/build controls and adverse outcomes."""
import hashlib
import json
import lzma
from pathlib import Path
import re
import xml.etree.ElementTree as ET
from inputs import SMALL, chunks, files, validate, N
from runner import PROOF, BUILD, SCAN


def digest(case, name):
    h, length = hashlib.sha256(), 0
    for b in chunks(case, name):
        h.update(b)
        length += len(b)
    return {"bytes": length, "sha256": h.hexdigest()}


def valid(check):
    return check["severity"] == "info" and len(check["check_tree"]) == 2 and all(
        any(x["result"] == "Valid" for x in leaf["proof_attempts"].values())
        for leaf in check["check_tree"])


def verify(case, data):
    row = json.loads(data["run.json"])
    inputs = files(case)
    assert row["case"] == case
    assert row["inputs"] == {k: digest(case, k) for k in inputs}
    long_line = case in {"tabs-next", "col-next"}
    expected = not long_line and case != "bad"
    assert row["scan"]["argv"] == SCAN + ["src/"+("p.adb" if "p.adb" in inputs else "main.adb")]
    assert row["scan"]["exit"] == int(long_line) and not row["scan"]["guard"]
    assert row["prove"]["argv"] == PROOF and row["prove"]["exit"] == int(not expected)
    assert not row["prove"]["guard"] and "gnat2why -c" in data["prove.log"]
    for stage in ("build", "execute"):
        assert (stage in row) == expected
        if expected:
            assert row[stage]["exit"] == 0 and not row[stage]["guard"]
    if expected:
        assert row["build"]["argv"] == BUILD and row["execute"]["argv"] == ["./obj/main"]
    if long_line:
        for name in ("scan.log", "prove.log"):
            assert "this line is longer than 32766 characters" in data[name]
            assert "p.adb:7:01" in data[name]
        assert not any(k.endswith(".spark") for k in data)
        return "expanded line rejected"

    # Each proof phase uses the authoritative file, also checked by the runner.
    units = {"main", "p"} if len(inputs) == 3 else {"main"}
    assert {k for k in data if k.endswith(".spark")} == {f"obj/gnatprove/{u}.spark" for u in units}
    proof = []
    for u in sorted(units):
        report = json.loads(data[f"obj/gnatprove/{u}.spark"])
        assert report["progress"] == "PROGRESS_PROOF" and report["stop_reason"] == "STOP_REASON_NONE"
        assert not report["skip_flow_proof"] and not report["skip_proof"]
        assert all(x == "all" for x in report["spark"].values())
        assert all(x["severity"] == "info" for x in report["flow"])
        proof.extend(report["proof"])
        if expected:
            for prefix in ("obj", "obj/gnatprove"):
                assert f"X 1 {u}." in data[f"{prefix}/{u}.ali"]
    if case == "null":
        assert not proof and report["entities"][" 1"]["sloc"] == [
            {"file": "main.adb", "line": 1, "column": 11}]
        return "null Main"
    assert len(proof) == 2
    for check in proof:
        assert check["rule"] == "VC_RANGE_CHECK"
        for term in ("file", "line", "col"):
            assert check[term] == check["check_"+term]
    if expected:
        assert all(map(valid, proof))
    if case == "instances":
        assert len(report["flow"]) == 2
        assert all((x["file"], x["line"], x["col"]) == ("main.adb", 10, 19) for x in proof)
        entities = report["entities"]
        assert {entities[f' {x["entity"]}']["sloc"][0]["line"] for x in proof} == {14, 15}
        trace = data["scan.log"]
        assert re.findall(r"new lo = (\d+)\s+new hi = (\d+)", trace) == [
            ("12288", "12738"), ("16384", "16834")]
        for n, name in ((14, "First"), (15, "Second")):
            for key in ("obj/main.ali", "obj/gnatprove/main.ali"):
                assert f"{n}V13 {name}[6]" in data[key]
            assert f"instantiation at main.adb:{n}" in data["prove.log"]
        why_sites(data, {
            "main__"+name: [f"GP_Check:{i}:VC_RANGE_CHECK:main.adb:10:19:instantiated:main.adb:{14+i}:4"]
            for i, name in enumerate(("first", "second"))})
        return "two instances"

    body = inputs["p.adb"]
    expected_sites = [(no, i+1) for no, line in enumerate(body.splitlines(), 1)
                      for i, b in enumerate(line.expandtabs()) if b == ord("+")]
    assert all(x["file"] == "p.adb" for x in proof)
    assert sorted((x["line"], x["col"]) for x in proof) == expected_sites
    for line, col in expected_sites:
        assert f"p.adb:{line}:{col}" in data["prove.log"]
        for path in (["obj/gnatprove/p.ali", "obj/p.ali"] if expected else ["obj/gnatprove/p.ali"]):
            assert re.search(rf"\b{line}r{col-2}\b", data[path])  # X in X + literal
    if case == "bad":
        first, second = sorted(proof, key=lambda x: x["col"])
        assert first["severity"] == "high" and valid(second)
        assert first["cntexmp_value"]["inputs"] == [{"kind":"variable", "name":"X", "value":"8"}]
        assert "upper bound for (X + 2)" in first["message"]["text"]
    package_sites(data, expected_sites, bad=case == "bad")
    return expected_sites


def controls(records):
    for case in SMALL:
        print(case, verify(case, records[case]))
    for path in ("obj/p.ali", "obj/gnatprove/p.ali"):
        def checksum(case):
            return re.search(r"^D p\.adb\s+\d+ (\w+)", records[case][path], re.M)[1]
        assert checksum("space") == checksum("split") == "99a09980"
    assert files("split")["p.adb"] != files("space")["p.adb"]


def package_sites(data, sites, bad=False):
    labels = [f"GP_Check:{i}:VC_RANGE_CHECK:p.adb:{n}:{j}" for i,(n,j) in enumerate(sites)]
    why_sites(data, {"p__update": labels}, bad)


def why_sites(data, expected, bad=False):
    """Bind each recorded session to its own work order, including the two instances."""
    root = "obj/gnatprove/"
    for suffix in (".gnat-json", "/why3session.xml"):
        assert {k for k in data if k.endswith(suffix)} == {root+k+suffix for k in expected}
    for name, labels in expected.items():
        order = name+".gnat-json"
        found = re.findall(r'GP_Check:[^"]+', data[root+order])
        assert sorted(found) == sorted(labels)
        xml = ET.fromstring(data[root+name+"/why3session.xml"])
        file, = xml.findall("file")
        assert [p.get("name") for p in file.findall("path")] == ["..", order]
        split, = file.findall("theory/goal/transf")
        assert split.get("name") == "split_goal_wp_conj"
        goals = split.findall("goal")
        assert [g.get("name") for g in goals] == [f"def'vc.{i}" for i in range(2*len(labels))]
        for i, goal in enumerate(goals):
            proved = not (bad and i == 1)
            assert (goal.get("proved") == "true") == proved
            results = [x.get("status") for x in goal.findall(".//result")]
            assert results == (["valid"] if proved else ["unknown"]*4)


def limits(records):
    from indexed import ALL
    from reader import ONLY_FLOW
    large = records["signed"]
    row = json.loads(large["follow.json"])
    digest2g = digest("signed", "main.adb")
    assert digest2g["bytes"] == N and row["inputs"] == {"main.adb": digest2g}
    assert row["prove"]["argv"] == PROOF and row["prove"]["exit"] == 1 and not row["prove"]["guard"]
    driver = "obj/gnatprove/data_representation_generation.log"
    named = records["indexed"]["signed"]
    for record, caller, main in [(large, 8983, "prove.log"), (named, 8010, "all.log")]:
        for label in [driver, main] + (["only-flow.log"] if record is named else []):
            assert "gpr-sinput.adb:473 range check failed" in record[label]
            assert f"gpr-nmsc.adb:{caller}" in record[label]
            assert "gnat2why -c" not in record[label]
        assert not any(k.endswith((".spark", ".ali")) for k in record)
    for name in ("null", "signed"):
        sample = records["indexed"][name]
        all_run = json.loads(sample["run.json"])
        diag = json.loads(sample["diagnosis.json"])
        assert diag["sha256"] == all_run["sha256"] == digest(name, "main.adb")["sha256"]
        assert all_run["all"]["argv"] == ALL and diag["driver"]["argv"] == ONLY_FLOW
        assert all_run["all"]["exit"] == diag["driver"]["exit"] == int(name == "signed")
        assert not all_run["all"]["guard"] and not diag["driver"]["guard"]
        assert "unrecognized option '-cargs:Ada'" in sample["flow.log"]  # pilot excluded
        assert json.loads(sample["diagnosis/options.json"])["global_gen_mode"]
        assert diag["options"]["sha256"] == hashlib.sha256(sample["diagnosis/options.json"].encode()).hexdigest()
        assert diag["binary"] in records["indexed-tools"] and diag["binary"] in records["tools"]
        if name == "null":
            assert not diag["direct"]["exit"] and "diagnosis/main~1.ali" in sample
            assert not all_run["build"]["exit"] and not all_run["execute"]["exit"]
            assert "lo = 8192\n  hi = 8261" in sample["diagnosis/reader.log"]
        else:
            assert "build" not in all_run and "execute" not in all_run
    for text in (large["scan.log"], named["diagnosis/reader.log"]):
        assert "file name = main.adb\n  lo = 8192\n  hi = 8191" in text
    for r in (row["scan"], row["plain"], json.loads(named["diagnosis.json"])["direct"]):
        assert r["guard"] and r["seconds"] >= 120 and r["exit"] == -9
    print("2^31 original bytes, GPR failures and three guarded stops checked")


def backend(records):
    from loci import COLUMNS, source
    from collision import application
    for name in [*map(str, COLUMNS), "close", "wide"]:
        control = name.isdecimal()
        data = records["loci" if control else "collision"][name]
        row = json.loads(data["run.json"])
        src = source(int(name)) if control else application(name == "wide")
        assert sum(map(len, src.values())) <= 4096
        assert "Accepted: silver." in data["check.log"]
        for label in ["check", "proof", "dump"] + (["run"] if control else ["silver", "execute"]):
            assert row[label]["exit"] == 0 and not row[label]["guard"]
        sites = [(n, j+1) for n, line in enumerate(src["p.adb"].splitlines(), 1)
                 for j,v in enumerate(line) if v == ord("+")]
        assert len(sites) == 2
        package_sites(data, sites)
        for path in ["obj/gnatprove/p.spark"] + ([] if control else ["silver-p~1.spark"]):
            proof = json.loads(data[path])["proof"]
            assert sorted((x["check_line"],x["check_col"]) for x in proof) == sites
            assert all(valid(x) and x["check_file"] == "p.adb" for x in proof)
        gimple, = (v for k,v in data.items() if k.endswith(".gimple"))
        emitted = [(int(n),int(j)) for n,j in re.findall(r"p.adb:(\d+):(\d+)\] R\db = x \+ 1;", gimple)]
        assert emitted == [(n, j % 256) for n, j in sites]
        if not control:
            baseline = Path(__file__).resolve().parents[2]/"source-cap-623-20261220/boundary.json"
            assert row["compiler"]["sha256"] == json.loads(baseline.read_bytes())["compiler"]
            assert "Success: all checks proved (68 checks)." in data["silver.log"]
            for k in ("obj/p.ali", "obj/gnatprove/p.ali"):
                assert all(re.search(rf"\b{n}r{j-2}\b", data[k]) for n,j in sites)
            assert not data["execute.log"]
            for f,line,ident in [("main.adb",4,b"X :"),("p.ads",3,b"Small")]:
                col = src[f].splitlines()[line-1].index(ident)+1
                assert json.loads(data[f"silver-{f}.json"])[0]["location"] == f"{f}:{line}:{col}"
            assert (len(set(emitted)) == 1) == (name == "wide")
        print(name, sites, "GIMPLE", emitted)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    validate()
    records = json.loads(lzma.decompress(Path(__file__).with_name("records.json.xz").read_bytes()))
    controls(records)
    limits(records)
    backend(records)
