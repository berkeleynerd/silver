"""Test Silver's indexed Main descriptor with vendor tools on fresh scratch."""
import json
import os
from pathlib import Path
import shutil
import sys
from inputs import validate, chunks
from runner import headroom, trial, tool_id, sha256

PROJECT_TEXT = b"""project Program is
   for Languages use ("Ada");
   for Source_Dirs use (".");
   for Source_Files use ("main.adb");
   for Main use ("main.adb");
   for Object_Dir use "obj";
   for Exec_Dir use "bin";
   package Naming is
      for Body ("Main") use "main.adb" at 1;
   end Naming;
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Program;
"""
ALL = """gnatprove -P program.gpr -U --mode=all --report=all --warnings=error
--checks-as-errors=on --level=2 --prover=cvc5,z3,altergo --steps=100000
--timeout=0 --memlimit=4000 -j1 --no-loop-unrolling -v""".split()
FLOW = """gnatprove -P program.gpr -U --mode=flow --report=all --warnings=error
--checks-as-errors=on -j1 -v --subdirs=second -cargs:Ada -gnatdl -gnatdd""".split()
BUILD = "gprbuild -P program.gpr -p -j1 -v -cargs:Ada -gnatdM".split()


def same(root, case):
    h = sha256()
    assert (root/"program.gpr").read_bytes() == PROJECT_TEXT
    with (root/"main.adb").open("rb") as f:
        for b in chunks(case, "main.adb"):
            assert f.read(len(b)) == b
            h.update(b)
        assert not f.read(1)
    return h.hexdigest()


def run(root, case):
    root.mkdir()
    row = dict(headroom(root), case=case)
    with (root/"main.adb").open("xb") as f:
        for part in chunks(case, "main.adb"):
            f.write(part)
    (root/"program.gpr").write_bytes(PROJECT_TEXT)
    row["sha256"] = same(root, case)
    for label, command in (("all", ALL), ("flow", FLOW), ("build", BUILD), ("execute", ["./bin/main"])):
        if label == "build" and (row["all"]["exit"] or row["all"]["guard"]):
            break
        if label == "execute" and row["build"]["exit"]:
            break
        result = trial(root, label, command)
        assert row["sha256"] == same(root, case)
        row[label] = result
        (root/"run.json").write_text(json.dumps(row, indent=2)+"\n")
        print(case, label, result, flush=True)


if __name__ == "__main__":
    if not __debug__ or len(os.sched_getaffinity(0)) > 2:
        raise RuntimeError("Enable assertions and use the assigned CPUs")
    validate()
    dest = Path(sys.argv[1]).resolve()
    dest.mkdir()
    driver = Path(shutil.which("gnatprove")).resolve()
    bins = driver.parents[1]/"libexec/spark/bin"
    (dest/"tools.json").write_text(json.dumps([tool_id(p) for p in
        [driver, bins/"gnat2why", bins/"gprbuild", bins/"gcc", shutil.which("gprbuild")]], indent=2)+"\n")
    for name in ("null", "signed"):
        run(dest/name, name)
