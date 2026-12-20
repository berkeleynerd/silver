"""Recreate the production reader, #708 private reader and count repair."""
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent/"native-positions-708-20261220"
ROOT = HERE.parents[2]


def prepare(work, mode, adapter):
    if mode not in ("control","before","after"):
        raise ValueError(mode)
    runpy.run_path(str(BASE/"variant/prepare.py"))["prepare"](ROOT,work,mode=="control")
    src = work/"src"
    if mode!="control":
        runpy.run_path(str(BASE/"refine.py"))["refine"](src)
    def edit(leaf,old,new):
        path=src/("silver_"+leaf)
        data=path.read_text()
        if data.count(old)!=1:
            raise RuntimeError(old)
        path.write_text(data.replace(old,new))
    if mode=="after":
        for leaf,field in (("scalar_expressions.ads","Additional"),
                           ("output_profile.adb","Leading_Groups, Nested")):
            key=field+" : Natural range 0 .. Max_Source_Length;"
            edit(leaf,key,key.replace("Max_Source_Length","Fixture_Max_Length"))
        # Undo the #708 decision to freeze a position-dependent counter.
        edit("output_profile.adb","Depth : Natural range 0 .. Max_Source_Length + 1;",
             "Depth : Literal_Position;")
    shutil.copyfile(BASE.parent/"public-table-705-20261220/native/probe.gpr", work/"probe.gpr")
    if adapter:
        end="end Silver_Output_Profile;"
        head="   function Probe (Text : String; Leading : Boolean) return Boolean"
        edit("output_profile.ads",end,head+";\n"+end)
        edit("output_profile.adb",end,head+" is\n"+
             "     (Group_Contains (Text, 1, (if Leading then Boolean_Operator else Matching_Close)));\n"+end)
        shutil.copyfile(HERE/"openings.adb",work/"test/openings.adb")


if __name__=="__main__":
    prepare(Path(sys.argv[1]),sys.argv[2],sys.argv[3]=="build")
