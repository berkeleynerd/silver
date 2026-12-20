"""Build the private opening-source proof from the existing derivation and two fresh certificates."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

from copies import HERE, ROOT

PROOF=ROOT/"proof"
BASE=PROOF/"Silver/ScalarPrecedenceOpeningSource.lean"


def generate(out):
    code=runpy.run_path(str(PROOF/"generate_source_certificate.py"))
    header=code["module_header"]()
    for ext,kind in (("ads","Spec"),("adb","Body")):
        file=out/"src"/("silver_scalar_expressions."+ext)
        name="trial715"+kind
        header += [f'def {name} : String := include_str "../src/{file.name}"',""]
        header += code["generate"](file.read_text(),name,name+"Tokens")
    (out/"Silver/OpeningBytes715.lean").write_text("\n".join(header+["end Silver.Source",""]))
    text=BASE.read_text()
    assert text.count("Max_Source_Length")==text.count("max_source_length")==3
    text=text.replace("Max_Source_Length","Fixture_Max_Length").replace("max_source_length","fixture_max_length")
    text=text.replace("Silver.ScalarExpression.Native.OpeningSource","Silver.ScalarExpression.Native.Opening715")
    text=text.replace("public import Silver.SourceDeclarations","public import Silver.SourceDeclarations\npublic import Silver.OpeningBytes715")
    text=text.replace("ValidText text","PrivateText text")
    definition="def PrivateText (text : Source) : Prop := 0 < text.length ∧ text.length ≤ 4265\n\n"
    text=text.replace("structure Interpreted ",definition+"structure Interpreted ")
    end="end Silver.ScalarExpression.Native.Opening715"
    assert text.count(end)==1
    text=text.replace(end,(HERE/"Count.lean").read_text()+"\n"+end)
    (out/"Silver/OpeningProof715.lean").write_text(text)


def run(out, cache, lean):
    assert __debug__ and len(os.sched_getaffinity(0))==2
    retained=HERE.parent/"public-table-705-20261220/retained"
    os.chdir(ROOT)
    audit=runpy.run_path(str(retained/"audit.py"))
    expected=json.loads((retained/"receipt.json").read_bytes())
    stage=cache.parents[6]
    assert stage/audit["PROOF"]/audit["LIB"]==cache
    assert lean==stage/audit["DIST"]/"bin/lean"
    live=json.loads((stage/".silver/linux-x86_64/lean-evidence.json").read_bytes())
    assert live["run_id"]==expected["project"]["lean_run"]
    assert audit["summary"](live["workspace_inputs_sha256"])==expected["project"]["workspace"]
    assert audit["summary"](live["inputs_sha256"])==expected["project"]["lean"]
    assert audit["cache"](stage,live)==expected["lean"]["cache"]
    print("Matched retained import directory", live["run_id"],flush=True)
    env=dict(os.environ, LEAN_PATH=str(out),LEAN_NUM_THREADS="2")
    def command(*args):
        p=subprocess.run([lean,"-j2","-DwarningAsError=true",*args],cwd=out,env=env,
                         capture_output=True,text=True)
        print(p.stdout,p.stderr,end="",flush=True)
        p.check_returncode()
        return p.stdout
    version=(PROOF/"lean-toolchain").read_text().strip().split(":v")[1]
    assert command("--version").startswith("Lean (version "+version+",")
    for folder,_,files in os.walk(cache/"Silver"):
        path=Path(folder)
        private=out/path.relative_to(cache)
        private.mkdir(parents=True,exist_ok=True)
        for file in files:
            if file.endswith((".olean",".olean.server",".olean.private",".ir")) and not file.startswith("AxiomAudit."):
                (private/file).symlink_to(path/file)
    modules=["OpeningBytes715","OpeningProof715","AxiomAudit"]
    for module in modules:
        for ext in ("lean","olean"):
            assert not (out/"Silver"/(module+"."+ext)).exists()
    generate(out)
    shutil.copyfile(PROOF/"Silver/AxiomAudit.lean",out/"Silver/AxiomAudit.lean")
    for name in modules:
        src = Path("Silver")/(name+".lean")
        print(name,sha256((out/src).read_bytes()).hexdigest(),flush=True)
        command("-o",src.with_suffix(".olean"),src)
    (out/"Audit.lean").write_text("import Silver.AxiomAudit\nimport Silver.OpeningProof715\n#silver_audit\n")
    log=command("Audit.lean")
    assert "Silver axiom audit passed" in log
    assert all("SILVER_MODULE Silver."+name+"\n" in log for name in modules[:2])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run(*map(Path,sys.argv[1:]))
