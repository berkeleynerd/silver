"""Build the #716 proof inputs in an isolated directory. Run with python3 -B."""
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PRIVATE = HERE.parent / "native-positions-708-20261220"
PROOF = ROOT / "proof"
MODULES = ("PositionNative", "TrialBindings", "TrialProfile", "TrialLexical", "TrialChecks")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check(ok, what):
    if not ok:
        raise ValueError(what)


def native():
    """Specialize only the domain-dependent declarations of the original module."""
    original = (PROOF / "Silver/ProcedureBindingsNativeEquations.lean").read_text()
    text = original.replace("import Silver.ProcedureBindingsNativeExpressions",
                            "import Silver.ProcedureBindingsNativeEquations")
    text = text.replace("Silver.ProcedureBindings.Native", "Silver.ProcedureBindings.Native.Relative")
    # Reuse the original definitions, denotation lemmas and witness verbatim by import.
    for start, stop in (("def validNameState", "structure Primitives"),
                        ("theorem unitUses_denotation", "theorem interpreted_lookupModel"),
                        ("theorem indexed_all_iff", "theorem formal_test"),
                        ("def modelCalls", "theorem model_primitives")):
        text = text[:text.index(start)] + text[text.index(stop):]
    check((text.count("4096"), text.count("4097")) == (1, 6), "native bounds")
    text = text.replace("4096", "limit").replace("4097", "limit + 1")
    text = text.replace("def ValidText", "variable (limit : Nat)\n\ndef ValidText")
    # The section variable is explicit. Supply it to each local definition
    # and lemma, leaving the production expression bodies and calls intact.
    names = re.findall(r"^(?:def|structure|theorem) (\w+)", text, re.M)
    use = r"(?<!def )(?<!structure )(?<!theorem )\b(" + "|".join(names) + r")\b"
    text = re.sub(use, r"\1 limit", text)
    return text.replace("modelCalls model_primitives limit", "modelCalls (model_primitives limit)")


def checks():
    """All procedure shape, header, expression and precondition checks with #708's three edits."""
    text = (PROOF / "Silver/ProcedureBindingsSourceChecks.lean").read_text()
    before = '''"text", "'", "length", "in", "1", "..", "max_source_length"'''
    contract = "Text'Length in 1 .. Max_Source_Length"
    check(text.count(before) == text.count(contract) == 3, "procedure contract edits")
    text = text.replace(before, before.replace("max_source_length", "fixture_max_length"))
    text = text.replace(contract, contract.replace("Max_Source_Length", "Fixture_Max_Length"))
    check(text.count('"max_source_length"') == 2, "retain both storage capacities")
    return (text.replace("Silver.ProcedureBindingsNativeEquations", "Silver.PositionNative")
            .replace("Silver.ProcedureBindingsSpecCertificate", "Silver.TrialBindings")
            .replace("Source.procedureBindingsSpecTokens", "Source.trialBindingsTokens")
            .replace("Silver.ProcedureBindings.SourceChecks", "Silver.ProcedureBindings.TrialChecks")
            .replace("Native.ValidText", "Native.Relative.ValidText 4265")
            .replace("Native.MetadataType", "Native.Relative.MetadataType 4265")
            .replace("Native.validMetadata_meaning Native.modelCalls Native.model_primitives",
                     "Native.Relative.validMetadata_meaning 4265 Native.modelCalls "
                     "(Native.Relative.model_primitives 4265)"))


def generate(out):
    """Use the actual refined input set, including bytes unchanged in the linked bodies."""
    variant = out / "refined"
    runpy.run_path(str(PRIVATE / "variant/prepare.py"))["prepare"](ROOT, variant, False)
    runpy.run_path(str(PRIVATE / "refine.py"))["refine"](variant / "src")
    record = json.loads(lzma.decompress((PRIVATE / "records.json.xz").read_bytes()))
    for path in sorted((variant / "src").iterdir()):
        for group in ("refined", "refined-bin"):
            inputs = record["runs"][group]["inputs"]
            check(inputs[f"$LAB/{group}/src/{path.name}"] == digest(path), path)
    for name in ("silver_procedure_bindings.adb", "silver_profile.adb", "silver_scalars.ads"):
        check((variant / "src" / name).read_bytes() == (ROOT / "src" / name).read_bytes(), name)
    build = runpy.run_path(str(PROOF / "generate_source_certificate.py"))
    for name, leaf in (("trialBindings", "procedure_bindings"), ("trialProfile", "profile"),
                       ("trialLexical", "output_lexical")):
        filename = f"silver_{leaf}.ads"
        path = variant / "src" / filename
        print(filename, digest(ROOT / "src" / filename), digest(path), flush=True)
        lines = build["module_header"]()
        lines += [f'def {name} : String := include_str "../refined/src/{filename}"', ""]
        lines += build["generate"](path.read_bytes().decode("ascii"), name, name + "Tokens")
        lines += ["end Silver.Source", ""]
        (out / "Silver" / (name[0].upper() + name[1:] + ".lean")).write_text("\n".join(lines))
    (out / "Silver/PositionNative.lean").write_text(native())
    (out / "Silver/TrialChecks.lean").write_text(checks())
    source = runpy.run_path(str(PRIVATE / "compare.py"))["source"]
    for case, size, offset in (("archive/4096", 4096, 3), ("sweep/4265", 4265, 5)):
        path = out / f"main-{size}.adb"
        path.write_bytes(source(1, size))
        row, = [r for r in record["results"]["comparison"]["rows"] if r[0] == case]
        check(row[1:3] == [size, digest(path)] and row[offset].startswith("accepted "), case)
        print(case, row[2], row[offset], flush=True)
