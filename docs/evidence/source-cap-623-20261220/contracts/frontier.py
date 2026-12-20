"""Retain a caller obligation and separately test two source cursor contracts."""
from pathlib import Path
import json
import sys
import probe


def guarded(case):
    files = probe.sources(case)
    files["rewards.ads"] = files["rewards.ads"].replace("range 1 .. 100", "range 1 .. 99")
    files["rewards.adb"] = files["rewards.adb"].replace(
        "      return Value + 1;", """      if Value = 99 then
         return 99;
      end if;
      return Value + 1;""")
    return files


SENTINEL = """function Sentinel (S : String) return Positive
  with SPARK_Mode, Global => null
is
begin
   return S'Length + 1;
end Sentinel;
"""

CURSOR = """procedure Consume (S : String; Used : in out Natural; Item : out Character)
  with SPARK_Mode, Global => null,
       Pre => Used < S'Length,
       Post => Used = Used'Old + 1 and then Used <= S'Length
         and then Item = S (S'First + Used'Old)
is
begin
   Item := S (S'First + Used);
   Used := Used + 1;
end Consume;
"""


def main(out):
    original = probe.sources
    # Two fresh applications with the same twelve guards and a saturating caller.
    variants = {name: guarded(name) for name in ("one", "four")}
    probe.CASES, probe.sources = tuple(variants), variants.__getitem__
    try:
        probe.measure(out)
    finally:
        probe.sources = original
    for name, src in (("sentinel", SENTINEL), ("consume", CURSOR)):
        root = out / name
        (root / "src").mkdir(parents=True)
        (root / "src" / (name + ".adb")).write_text(src)
        (root / "probe.gpr").write_text(probe.GPR.replace('   for Main use ("main.adb");\n', ""))
        row = probe.run(root, ["gnatprove", *probe.OPTIONS], "proof")
        assert (root / "src" / (name + ".adb")).read_text() == src
        (root / "run.json").write_text(json.dumps(row, indent=2) + "\n")
        print(name, row, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main(Path(sys.argv[1]).resolve())
