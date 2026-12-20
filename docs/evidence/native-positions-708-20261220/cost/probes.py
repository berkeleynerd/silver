"""Build two observer adapters in separate directories."""

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(*cmd, cwd):
    subprocess.run(cmd, cwd=cwd, check=True)


def probe(work, source):
    spec = json.loads((source / "changes.json").read_text())
    for path, record in spec["files"].items():
        data = (source / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != record["built"]:
            raise ValueError(f"Input changed at {path}")
        dest = work / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    file = work / "test/read_table.adb"
    text = file.read_text()
    end = "end Read_Table;\n"
    if text.count(end) != 1 or not text.endswith(end):
        raise ValueError("unexpected adapter")
    file.write_text("with GNAT.Secondary_Stack_Info;\n" + text.removesuffix(end) + """   declare
      Peak : constant Long_Long_Integer := GNAT.Secondary_Stack_Info.SS_Get_Max;
   begin
      Ada.Text_IO.Put_Line (Ada.Text_IO.Standard_Error, "SECONDARY" & Peak'Image);
   end;
end Read_Table;
""")
    run("gprbuild", "-P", work / "harness.gpr", "-p", "-j1", "-XSILVER_HOST=linux-x86_64",
        "-cargs:Ada", "-fstack-usage", "-gnatR2s", "-bargs", "-u1",
        "-largs", work.parent / "copies.o", "-Wl,--wrap=memcpy", cwd=work)
    objects = sorted((source / "obj").glob("silver_*.o"))
    if len(objects) != 17:
        raise ValueError("unexpected #705 object set")
    for obj in objects:
        if obj.read_bytes() != (work / "obj" / obj.name).read_bytes():
            raise ValueError(f"instrumentation changed Silver object {obj.name}")


if __name__ == "__main__":
    work, control, positions = map(Path, sys.argv[1:])
    flags = ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
    run(*flags, HERE / "rss.c", "-o", work / "rss", cwd=work)
    run(*flags, "-c", HERE / "copies.c", "-o", work / "copies.o", cwd=work)
    probe(work / "control", control)
    probe(work / "positions", positions)
