"""Compare exact helper results and complete admissions at the opening boundaries."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HEADER = "with Silver_IO;\nprocedure Main is\n   pragma SPARK_Mode (On);\n"
FORMS = {
    "integer":("   A : Integer := ","1",";\nbegin\n   A := 1;\nend Main;\n"),
    "string":("   S : constant String := ",'"x"',";\nbegin\n   Silver_IO.Put_Line (S);\nend Main;\n"),
    "relation":("begin\n   if ","1 = 1",' then\n      Silver_IO.Put_Line ("x");\n   end if;\nend Main;\n'),
    "call":("begin\n   Silver_IO.Put_Line (",'"x"',");\nend Main;\n"),
}


def fixtures():
    for count in (1,4095,4096,4097,4098,4099,4265):
        for mode in ("run","leading","nested"):
            yield mode,count,mode,"("*count
    for form,(prefix,value,suffix) in FORMS.items():
        def main(opens, closes):
            return HEADER+prefix+"("*opens+value+")"*closes+suffix
        minimum=len(main(0,0))
        for size in (4096,4265):
            n=(size-minimum)//2
            yield form+"-balanced",size,"main",main(n,n).ljust(size)
        for n in (0,1,4095,4096,4097,4098,4099,4100,4265-minimum):
            yield form,n,"main",main(n,0)
    for n in (4096,4097,4098,4099):
        yield "mixed",n,"leading","("*n+"x"+"("*100


def run(work):
    rows=[]
    for group,n,mode,text in fixtures():
        digest=sha256(text.encode("ascii")).hexdigest()
        obs={}
        for v in ("control","before","after"):
            if mode!="main" and len(text)>(4096 if v=="control" else 4265):
                continue
            exe=work/v/"bin/openings"
            trial=subprocess.run([exe,mode,text],capture_output=True,check=True,timeout=20)
            assert not trial.stderr and trial.stdout.count(b"\n")==1
            obs[v]=trial.stdout.decode().strip()
        rows.append([group,n,mode,len(text),digest,obs])
        print(group,n,len(text),obs,flush=True)
    return rows


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data=run(Path(sys.argv[1]))
    Path(sys.argv[2]).write_text(json.dumps(data,indent=2)+"\n")
