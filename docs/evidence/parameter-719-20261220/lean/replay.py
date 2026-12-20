"""Replay the focused #719 Lean study with the verified retained Linux cache."""
import json
import lzma
from pathlib import Path
import re
import shutil
import sys

from prepare import HERE, IMPORTS, NAMES, PROOF, ROOT, check, compile_module, digest, prepare, run

PROOFS = ("ParameterState", "ParameterShape", "ParameterImports", "ParameterCallees",
          "ParameterContract", "ParameterPost", "ParameterSample", "ParameterBoundary")


def source_ranges(out):
    """External byte checks on #719 native inputs and whole callee declarations."""
    packet = HERE.parent / "native.json.xz"
    inputs = json.loads(lzma.decompress(packet.read_bytes()))["run"]["inputs"]
    refined = out / "refined/src"
    for path in refined.iterdir():
        check(digest(path) == inputs["$LAB/native/src/" + path.name], path)
    print("Native #719", digest(packet), flush=True)
    # (private first and last inclusive, line shift from baseline, changed Text lengths)
    groups = {
        "silver_output_profile.adb": [
            (1, 31, 0, 0), (281, 358, 0, 1), (360, 382, 0, 2),
            (386, 400, 0, 1), (402, 418, 0, 1), (420, 487, 0, 3),
            (2830, 2854, 1, 1), (8643, 8657, 1, 1),
            (8658, 8709, 1, 2), (8991, 9035, 1, 1)],
        "silver_output_lexical.ads": [(134, 162, 0, 2)],
        "silver_procedure_bindings.ads": [(1, 111, 0, 3)],
    }
    old = b"Text'Length in 1 .. Max_Source_Length"
    new = b"Text'Length in 1 .. Fixture_Max_Length"
    for name, ranges in groups.items():
        baseline = ROOT / "src" / name
        actual = refined / name
        before = baseline.read_bytes().splitlines(keepends=True)
        after = actual.read_bytes().splitlines(keepends=True)
        for first, last, shift, count in ranges:
            ref = b"".join(before[first - shift - 1:last - shift])
            sample = b"".join(after[first - 1:last])
            check(ref.count(old) == count and ref.replace(old, new) == sample, (name, first, last))
        print("Checked", name, digest(baseline), digest(actual), ranges, flush=True)


def audit(lean, out):
    source_ranges(out)
    for name in PROOFS:
        path = HERE / (name + ".lean")
        check(digest(path) == digest(out / "Silver" / path.name), name)
    for path in [*sorted(HERE.glob("*.py")), NAMES / "receipt.txt",
                 PROOF / "generate_source_certificate.py"]:
        print(path.relative_to(ROOT), digest(path), flush=True)
    shutil.copyfile(PROOF / "Silver/AxiomAudit.lean", out / "Silver/AxiomAudit.lean")
    compile_module(lean, out, "AxiomAudit")
    expected = ("AxiomAudit", *IMPORTS, "StepFragment", *PROOFS)
    driver = "".join(f"import Silver.{name}\n" for name in expected)
    (out / "Audit.lean").write_text(driver + "#silver_audit\n")
    result = run(lean, out, "Audit.lean")
    modules = re.findall(r"^SILVER_MODULE Silver\.(\S+)$", result, re.M)
    check(set(expected) <= set(modules) and "Silver axiom audit passed" in result,
          "missing module or audit")
    print("Silver modules", len(modules), flush=True)


def main(stage, out):
    out.mkdir(parents=True, exist_ok=True)
    lean = prepare(stage, out)
    for name in PROOFS:
        path = HERE / (name + ".lean")
        shutil.copyfile(path, out / "Silver" / path.name)
        compile_module(lean, out, name)
    audit(lean, out)


if __name__ == "__main__":
    main(*(Path(p).resolve() for p in sys.argv[1:]))
