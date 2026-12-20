"""Recheck the #716 inputs and reconstruct the exact refined #708 caller."""
from pathlib import Path
import re
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
NAMES = HERE.parents[1] / "names-716-20261220"
sys.path.insert(0, str(NAMES))

from environment import compile_module, environment, run
from materialize import PROOF, ROOT, check, digest

IMPORTS = ("PositionNative", "PositionMeaning", "PositionSamples")


def fragment(out):
    path = out / "refined/src/silver_output_profile.adb"
    baseline = ROOT / "src" / path.name
    private = path.read_bytes()
    public = baseline.read_bytes()
    check(digest(path) == "9a9d6092e536d66b5fb83a2f6fcdcc7e55ff522227fda8c9f8c80d729db22226", path)
    # Unique contiguous group from the result type to the next declaration.
    def select(data, first):
        start = b"   type Procedure_Parameter_Step_Result is record\n"
        end = b"   function Procedure_Parameters_Model\n"
        check(data.count(start) == 1 and data.count(end) == 2, "step boundaries")
        a = data.index(start)
        b = data.index(end, a)
        check(data[:a].count(b"\n") + 1 == first, first)
        check(data[a:b].count(b"\n") == 45, "full declarations")
        check(data.lower().count(b"function procedure_parameter_step\n") == 2, "overloads")
        return data[a:b]

    now = select(private, 8991)
    old = select(public, 8990)
    domain = b"Text'Length in 1 .. Max_Source_Length"
    check(old.count(domain) == 1 and old.replace(domain, domain.replace(
        b"Max_Source_Length", b"Fixture_Max_Length")) == now, "step diff")
    sample = out / "step.adb"
    sample.write_bytes(now)
    print("Profile", digest(baseline), digest(path), "step", digest(sample), flush=True)
    gen = runpy.run_path(str(PROOF / "generate_source_certificate.py"))
    lines = gen["module_header"]()
    lines += ['def stepFragment : String := include_str "../step.adb"', ""]
    lines += gen["generate"](now.decode("ascii"), "stepFragment", "stepFragmentTokens")
    lines += ["end Silver.Source", ""]
    (out / "Silver/StepFragment.lean").write_text("\n".join(lines))


def prepare(stage, out):
    lean = environment(stage, out)
    receipt = (NAMES / "receipt.txt").read_text()
    for name in ("environment.py", "materialize.py", *IMPORTS):
        src = NAMES / name if name.endswith(".py") else out / "Silver" / (name + ".lean")
        if name in IMPORTS[1:]:
            shutil.copyfile(NAMES / src.name, src)
        recorded = re.findall(r"^" + re.escape(name) + r" ([0-9a-f]{64})$", receipt, re.M)
        check(recorded and digest(src) == recorded[-1], name)
    fragment(out)
    for name in (*IMPORTS, "StepFragment"):
        compile_module(lean, out, name)
    return lean
