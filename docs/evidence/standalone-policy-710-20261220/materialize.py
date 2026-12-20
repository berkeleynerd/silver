"""Hold the #708 reader fixed while varying just one report predicate."""
from pathlib import Path
import runpy
import shutil
import sys


def setup(repo, lab, variant):
    ev = repo / "docs/evidence"
    reader = ev / "native-positions-708-20261220"
    runpy.run_path(str(reader / "variant/prepare.py"))["prepare"](repo, lab, False)
    runpy.run_path(str(reader / "refine.py"))["refine"](lab / "src")
    for f in (repo / "src").iterdir():
        if f.is_file() and not (lab / "src" / f.name).exists():
            shutil.copyfile(f, lab / "src" / f.name)
    for probe in ("report_projection_probe.adb", "library_reports_probe.adb"):
        shutil.copyfile(repo / "tests" / probe, lab / "test" / probe)
    shutil.copyfile(ev / "public-table-705-20261220/native/probe.gpr", lab / "probe.gpr")
    if variant == "control":
        return
    if variant != "local":
        raise ValueError(variant)
    body = lab / "src/silver_library_reports.adb"
    old = """     (Source'First = 1 and then Source'Length <= 4_096 and then Item.First >= 1 and then Item.First < Item.After
      and then Item.After <= Source'Length + 1);"""
    new = """     (Source'First = 1 and then Item.First >= 1 and then Item.First < Item.After
      and then Item.After - 1 <= Source'Length and then Item.After - Item.First <= 4_096);"""
    text = body.read_text()
    where = text.index("   function Source_Name_Valid\n     (Source : String; Item : Procedure_Bindings.Signature)")
    if text[:where].count("\n") != 1594 or text[where:].index(old) != text[where:].index("\n     (Source'First") + 1:
        raise ValueError("Unexpected signature location")
    body.write_text(text[:where] + text[where:].replace(old, new, 1))


if __name__ == "__main__":
    setup(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
