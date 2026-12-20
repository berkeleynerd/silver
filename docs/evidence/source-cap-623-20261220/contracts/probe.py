"""Fresh Ada/SPARK comparisons for Silver #625 and #632. No production changes."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "native"))
from overlay import overlay

GPR = """project Probe is
   for Source_Dirs use ("src");
   for Object_Dir use "obj";
   for Main use ("main.adb");
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
"""
OPTIONS = """-P probe.gpr --subdirs=explore/measure -U --mode=all --report=all
--warnings=continue --checks-as-errors=on --level=2 --prover=cvc5,z3,altergo
--steps=100000 --timeout=0 --memlimit=1000 -j1 --no-loop-unrolling
--no-inlining --debug-save-vcs -v""".split()
CASES = ("one", "four", "space", "bad", "wide")


def sources(case):
    assert case in CASES
    count = 1 if case == "one" else 4
    width = 12 // count
    result = "Integer" if case == "wide" else "Points"
    spec = """package Rewards is
   pragma SPARK_Mode (On);
   subtype Points is Integer range 0 .. 99;
   subtype Display is Integer range 1 .. 100;
   function Show (Place, X : Integer) return Display;
end Rewards;
"""
    body = """package body Rewards is
   pragma SPARK_Mode (On);
"""
    for group in range(count):
        body += f"""   function Pick_{group} (Place, X : Integer) return {result} is
   begin
"""
        for i in range(group * width + 1, (group + 1) * width + 1):
            addend = 2 if i == 1 and case == "bad" else i
            body += f"""      if Place = {i} and then X in 0 .. {99-i} then
         return X + {addend};
      end if;
"""
        body += f"""      return 0;
   end Pick_{group};
"""
    body += f"""   function Show (Place, X : Integer) return Display is
      Value : {result};
   begin
      case Place is
"""
    for g in range(count):
        body += f"""         when {g*width+1} .. {(g+1)*width} => Value := Pick_{g} (Place, X);
"""
    body += """         when others => Value := 0;
      end case;
      return Value + 1;
   end Show;
end Rewards;
"""
    if case == "space":
        body = body.replace("   function Pick_0", "    function Pick_0")
    return {"rewards.ads": spec, "rewards.adb": body, "main.adb": """with Rewards;
procedure Main is
   pragma SPARK_Mode (On);
begin
   if Rewards.Show (1, 1) = 2 then
      null;
   end if;
end Main;
"""}


def free_mib():
    return int(re.search(r"MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) // 1024


def process_kib(pid):
    pending, seen, total = [pid], set(), 0
    while pending:
        child = pending.pop()
        if child in seen:
            continue
        seen.add(child)
        path = Path("/proc") / str(child)
        try:
            for task in (path / "task").iterdir():
                pending.extend(map(int, (task / "children").read_text().split()))
            total += int((path / "statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE") // 1024
        except (OSError, IndexError):
            pass
    return total


def run(root, command, label):
    with (root / (label + ".log")).open("w") as log:
        peak = 0
        start = time.monotonic()
        p = subprocess.Popen(command, cwd=root, stdout=log, stderr=subprocess.STDOUT,
                             start_new_session=True)
        try:
            while p.poll() is None:
                peak = max(peak, process_kib(p.pid))
                if (peak > 8*1024**2 or time.monotonic()-start > 120 or free_mib() < 12288
                        or shutil.disk_usage(root).free < 4*1024**3):
                    raise RuntimeError("Resource guard")
                time.sleep(.02)
        finally:
            if p.poll() is None:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
    return dict(exit=p.returncode, seconds=round(time.monotonic()-start, 3), peak_tree_kib=peak)


def measure(out):
    assert len(os.sched_getaffinity(0)) <= 2 and free_mib() > 24576
    out.mkdir(parents=True)
    driver = overlay(out / "vendor")
    for case in CASES:
        root = out / case
        (root / "src").mkdir(parents=True)
        files = sources(case)
        for name, text in files.items():
            (root / "src" / name).write_bytes(text.encode("ascii"))
        (root / "probe.gpr").write_text(GPR)
        (root / "capture").mkdir()
        os.environ["CAPTURE"] = str(root / "capture")
        data = dict(input_sha256={k: hashlib.sha256(v.encode()).hexdigest() for k, v in files.items()},
                    proof=run(root, [driver, *OPTIONS], "proof"))
        if data["proof"]["exit"] == 0:
            data["build"] = run(root, ["gprbuild", "-P", "probe.gpr", "-p", "-j1"], "build")
            if data["build"]["exit"] == 0:
                data["execution"] = run(root, [root / "obj/main"], "execution")
        assert all((root / "src" / k).read_bytes() == v.encode("ascii") for k, v in files.items())
        (root / "run.json").write_text(json.dumps(data, indent=2) + "\n")
        print(case, data, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    measure(Path(sys.argv[1]).resolve())
