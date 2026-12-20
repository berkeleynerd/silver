"""Recheck #716 with the retained production import tree and an empty output directory."""
from pathlib import Path
import re
import shutil
import sys

from environment import compile_module, prepare, run
from materialize import HERE, MODULES, PROOF, check, digest
from obligations import offline

PROOFS = ("PositionMeaning", "PositionSamples", "PositionSources")


def audit(lean, out):
    print("Shared native checks", offline(), flush=True)
    for path in [*sorted(HERE.glob("*.py")), HERE / "production.json",
                 PROOF / "Silver/ProcedureBindingsNativeEquations.lean",
                 PROOF / "Silver/ProcedureBindingsSourceChecks.lean"]:
        print(path.name, digest(path), flush=True)
    for name in PROOFS:
        file = name + ".lean"
        check(digest(HERE / file) == digest(out / "Silver" / file), name)
    shutil.copyfile(PROOF / "Silver/AxiomAudit.lean", out / "Silver/AxiomAudit.lean")
    compile_module(lean, out, "AxiomAudit")
    expected = ("AxiomAudit", *MODULES, *PROOFS)
    driver = "".join(f"import Silver.{name}\n" for name in expected)
    (out / "Audit.lean").write_text(driver + "#silver_audit\n")
    result = run(lean, out, "Audit.lean")
    imported = re.findall(r"^SILVER_MODULE Silver\.(\S+)$", result, re.M)
    check(set(expected) <= set(imported) and "Silver axiom audit passed" in result,
          "missing module or failed audit")
    print("Silver modules", len(imported), flush=True)


def main(stage, out):
    out.mkdir(parents=True, exist_ok=True)
    lean = prepare(stage, out)
    for name in PROOFS:
        source = HERE / (name + ".lean")
        shutil.copyfile(source, out / "Silver" / source.name)
        compile_module(lean, out, name)
    audit(lean, out)


if __name__ == "__main__":
    main(*(Path(p).resolve() for p in sys.argv[1:]))
