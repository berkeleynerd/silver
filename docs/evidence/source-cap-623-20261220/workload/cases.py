"""Unannotated, finite Ada/SPARK applications. One monitored assignment in Update."""
from pathlib import Path

PROJECT = """project Program is
   for Source_Files use ("main.adb", "p.ads", "p.adb");
   for Main use ("main.adb");
   for Object_Dir use "obj";
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Program;
"""
MAIN = """with P;
procedure Main is
   pragma SPARK_Mode (On);
   X : P.Small := 1;
begin
   P.Update (X);
end Main;
"""
INC = """      if X < 9 then
         X := (X + 1);
      end if;
"""

def procedure(name, before):
    sign = f"   procedure {name} (X : in out Small)"
    return sign + ";\n", sign + " is\n   begin\n" + before + INC + f"   end {name};\n"


def generate(kind, n):
    specs = "package P is\n   pragma SPARK_Mode (On);\n   subtype Small is Integer range 0 .. 9;\n"
    state, helpers, before = "", "", ""
    for i in range(1, n + 1):
        if kind == "unused":
            decl, body = procedure(f"U{i}", "")
            specs += decl
            helpers += body
        elif kind in ("fan", "block", "expr"):
            sign = f"   function F{i} (Y : in Small) return Small"
            specs += sign + ";\n"
            value = "Y" if i == 1 or kind == "fan" else f"F{i-1} (Y)"
            if kind == "expr":
                helpers += sign + f" is ({value});\n"
            else:
                helpers += sign + f" is\n   begin\n      return {value};\n   end F{i};\n"
            if kind == "fan" or i == n:
                before += f"      X := F{i} (X);\n"
        elif kind == "branch":
            before += f"      if X = {i % 10} then\n         X := {(i+1) % 10};\n      end if;\n"
        elif kind == "state":
            state += f"   S{i} : Small := {i % 10};\n"
            before += f"      if X < S{i} then\n         X := S{i};\n      end if;\n      S{i} := X;\n"
        else:
            raise ValueError(kind)
    decl, body = procedure("Update", before)
    return {"main.adb": MAIN, "p.ads": specs + decl + "end P;\n",
            "p.adb": "package body P is\n   pragma SPARK_Mode (On);\n" + state + helpers + body + "end P;\n",
            "program.gpr": PROJECT}


def emit(root, kind, n):
    files = generate(kind, n)
    for name, contents in files.items():
        (root / name).write_bytes(contents.encode("ascii"))
    lines = files["p.adb"].splitlines()
    update = next(i for i, s in enumerate(lines, 1) if "procedure Update" in s)
    ranges = [i for i, line in enumerate(lines, 1) if line.strip() == "X := (X + 1);"]
    assert len(ranges) == (n + 1 if kind == "unused" else 1)
    return update, ranges
