"""Derive one private storage control from the reviewed #708 position variant."""

from pathlib import Path
import runpy
import shutil
import sys


def replace_one(text, old, new):
    if text.count(old) != 1:
        raise ValueError(old)
    return text.replace(old, new)


def setup(repo, variant, work, mode):
    runpy.run_path(str(variant))["prepare"](repo, work, False)
    here = Path(__file__).resolve().parent
    for leaf in ("storage_test.adb", "storage_hit.adb"):
        shutil.copyfile(here / leaf, work / "test" / leaf)
    project = work / "harness.gpr"
    project.write_text(replace_one(project.read_text(), '"read_table.adb"', '"storage_test.adb"'))

    # Observe only true storage equalities, keeping the old test order.
    body = work / "src/silver_output_profile.adb"
    code = body.read_text()
    start = code.index("   function Procedure_Declaration_At\n", code.index("   end Procedure_Body_At;"))
    stop = code.index("   end Procedure_Declaration_At;", start)
    guard = code[start:stop]
    tables = [("procedures", "Count", "Max_Procedures", 29),
              ("formals", "Parameter_Count", "Max_Formals", 7)]
    spec = work / "src/silver_procedure_bindings.ads"
    limits = spec.read_text()
    for key, field, bound, divisor in tables:
        expr = f"State.Procedures.{field} = Procedures.{bound}"
        trace = (f'Storage_Hit ("{key}", State.Procedures.Count, '
                 'State.Procedures.Parameter_Count, First, After, Arguments)')
        guard = replace_one(guard, expr, f"({expr} and then {trace})")
        declaration = f"{bound} : constant Positive := "
        old = declaration + f"Max_Source_Length / {divisor};"
        new = old
        if mode == "formals" and key == "formals":
            # A static singleton triggers two diagnostics on unreachable
            # successors. Only change the bound, leaving both checks intact.
            new = declaration + "Positive'Value (\"1\");"
        elif mode == key or (mode == "literal" and key == "formals"):
            new = declaration + "1;"
        limits = replace_one(limits, old, new)
    body.write_text("with Storage_Hit;\n" + code[:start] + guard + code[stop:])
    spec.write_text(limits)


if __name__ == "__main__":
    setup(*map(Path, sys.argv[1:4]), sys.argv[4])
