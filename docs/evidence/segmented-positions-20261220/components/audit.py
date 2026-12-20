"""Check saved measurements or archive a new run and produce the table."""
import json
import lzma
from pathlib import Path
import re
import shlex
import sys

from measure import sources


def alis(directory):
    return {p.stem: [s for s in p.read_text().splitlines() if s.startswith(("U ", "D "))]
            for p in directory.glob("*.ali") if p.stem != "b__main"}


def collect(root):
    record = {"files": {str(p.relative_to(root)): p.read_bytes().decode("ascii") for p in
                        [root / "probe.gpr", *sorted((root / "src").iterdir())]}}
    for mode in ("focus", "whole"):
        directory = root / "obj/explore" / mode / "gnatprove"
        row = json.loads((root / (mode + ".json")).read_bytes())
        row["alis"] = alis(directory)
        row["reports"] = {p.stem: json.loads(p.read_bytes()) for p in directory.glob("*.spark")}
        tasks = []
        for p in (root / mode).glob("*.json"):
            job = json.loads(p.read_bytes())
            assert job["solver"] == "cvc5" and job["argv"][-1].endswith(".smt2")
            tasks.append(p.with_suffix(".smt2").read_bytes().decode("ascii"))
        assert len(tasks) == len(list((root / mode).glob("*.smt2")))
        row["tasks"] = sorted(tasks)
        record[mode] = row
    if (root / "build.log").is_file():
        log = (root / "build.log").read_text().splitlines()
        assert any("/gnatbind -o b__main.adb " in line for line in log)
        assert log[-1].endswith(" -o main")
        record["link"] = [Path(s).name for s in shlex.split(log[-1]) if s.endswith(".o")]
        record["build_alis"] = alis(root / "obj")
        for stage in ("build", "execute"):
            record[stage] = json.loads((root / (stage + ".json")).read_bytes())
        assert (root / "execute.log").read_bytes() == b""
    return record


def check_report(unit, report, last, bad):
    assert report["progress"] == "PROGRESS_PROOF"
    assert report["stop_reason"] == "STOP_REASON_NONE"
    assert set(report["spark"].values()) == {"all"} and not report["warn_error"]
    assert not (report["skip_proof"] or report["skip_flow_proof"] or report["pragma_assume"])
    if unit == "main":
        assert not report["flow"] and not report["proof"]
        return
    leaf = unit == f"layer{last}"
    flow, = report["flow"]
    assert flow["rule"] == "SUBPROGRAM_TERMINATION" and flow["severity"] == "info"
    checks = sorted((c["file"], c["line"], c["col"], c["rule"], c["severity"])
                    for c in report["proof"])
    assert checks == [(unit + ".adb", 6, 19, "VC_OVERFLOW_CHECK", "info"),
                      (unit + ".adb", 6, 19, "VC_RANGE_CHECK", "high" if leaf and bad else "info")]

    def key(arg):
        name = report["entities"][f" {arg['arg']}"]["name"]
        return name.lower(), arg["predicate"]

    edges = {key(entry["claim"]): {key(c) for c in entry["assumptions"]}
             for entry in report["assumptions"]}
    claim = (unit + ".step", "CLAIM_AORTE")
    if leaf and bad:
        assert claim not in edges
    elif leaf:
        assert edges[claim] == set()
    else:
        child = 1 if unit == "root" else int(unit[5:]) + 1
        assert edges[claim] == {(f"layer{child}.step", k)
                                for k in ("CLAIM_AORTE", "CLAIM_EFFECTS")}


def check_alis(data, packages, main):
    assert set(data) == packages | ({"main"} if main else set())
    for name, lines in data.items():
        assert any(s.split()[2] == name + ".adb" for s in lines if s.startswith("U "))
    for name in (["root", "main"] if main else ["root"]):
        deps = {s.split()[1] for s in data[name] if s.startswith("D ")}
        assert deps - {"system.ads"} == {p + ".ads" for p in packages} | {name + ".adb"}


def audit(data):
    baseline = None
    for case in ("1", "4", "8", "bad"):
        bad = case == "bad"
        length = 8 if bad else int(case)
        record = data[case]
        assert record["files"] == sources(length, bad)
        names = {Path(p).name for p in record["files"] if p.startswith("src/")}
        packages = {"root", *(f"layer{i}" for i in range(1, length + 1))}
        for mode in ("focus", "whole"):
            row = record[mode]
            whole = mode == "whole"
            assert row["exit"] == int(bad and whole)
            assert set(row["accessed"]) == names
            check_alis(row["alis"], packages, whole)
            reports = row["reports"]
            assert set(reports) == (packages | {"main"} if whole else {"root"})
            for unit, report in reports.items():
                check_report(unit, report, length, bad)
            tasks = row["tasks"]
            root = [s for s in tasks if ';; File "root.ads"' in s]
            assert root == record["focus"]["tasks"]
            assert sorted(map(len, root)) == [1591, 1595, 1661, 1662]
            bounds = ["(<= (- 2147483648) (+ y 1))", "(<= (+ y 1) 2147483647)",
                      "(in_range o1) (<= 0 o1)", "(in_range o1) (<= o1 99)"]
            assert all(sum(b in task for task in root) == 1 for b in bounds)
            normalized = [re.sub(r"temp___[0-9]+", "temp", s) for s in root]
            baseline = baseline or normalized
            assert normalized == baseline
            if not bad or not whole:
                assert len(tasks) == 4 * (len(packages) if whole else 1)
            size = sum(len(record["files"]["src/" + n]) for n in names)
            print(case, mode, "Ada bytes", size, "files", len(names), "ALIs", len(row["alis"]),
                  "reports", len(reports), "checks",
                  *(sum(len(r[k]) for r in reports.values()) for k in ("flow", "proof")),
                  "SMT count/max/total", len(tasks), max(map(len, tasks)), sum(map(len, tasks)))
        if bad:
            assert "build" not in record
            assert record["focus"]["tasks"] == data["8"]["focus"]["tasks"]
        else:
            assert record["build"]["exit"] == record["execute"]["exit"] == 0
            assert set(record["build"]["accessed"]) == names
            check_alis(record["build_alis"], packages, True)
            assert set(record["link"]) == {p + ".o" for p in packages | {"main", "b__main"}}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if len(sys.argv) == 3:
        rows = {case: collect(Path(sys.argv[1]) / case) for case in ("1", "4", "8", "bad")}
        audit(rows)
        with lzma.open(sys.argv[2], "xt") as f:
            json.dump(rows, f, sort_keys=True)
    else:
        with lzma.open(Path(__file__).with_name("cases.json.xz"), "rt") as f:
            audit(json.load(f))
