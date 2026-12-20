"""Exact ASCII sources for isolated GNAT and GNATprove trials."""
from itertools import repeat

N = 2**31
BLOCK = 4096
NULL = b"procedure Main is\n   pragma SPARK_Mode (On);\nbegin\n   null;\nend Main;"
PROJECT = b"""project Probe is
   for Source_Dirs use ("src");
   for Object_Dir use "obj";
   for Main use ("main.adb");
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
"""
SPEC = b"""package P is
   pragma SPARK_Mode (On);
   subtype Small is Integer range 0 .. 9;
   procedure Update (X : in out Small);
end P;--unit boundary"""
BODY = b"""package body P is
   pragma SPARK_Mode (On);
   procedure Update (X : in out Small) is
   begin
      if X < 9 then
"""
PAIR = b"X := (X + 1); end if; if X < 9 then X := (X + 1);"
END = b"""
      end if;
   end Update;
end P;"""
CALL = b"""with P;
procedure Main is
   pragma SPARK_Mode (On);
   X : P.Small := 1;
begin
   P.Update (X);
end Main;"""
INSTANCE = b"""procedure Main is
   pragma SPARK_Mode (On);
   subtype Small is Integer range 0 .. 9;
   generic
      Limit : Small;
   function Next (X : Small) return Small;
   function Next (X : Small) return Small is
   begin
      if X < Limit then
         return X + 1;
      end if;
      return X;
   end Next;
   function First is new Next (5);
   function Second is new Next (9);
   Y : Small := 1;
begin
   Y := First (Y);
   Y := Second (Y);
end Main;"""
SMALL = ("null", "split", "space", "bad", "instances", "col-ok", "col-next",
         "tabs-ok", "tabs-next", "multiline", "line-99999", "line-100000")
LARGE = ("signed",)


def coordinates(unit, instance, pos):
    return unit, instance, *divmod(pos, BLOCK)


def arithmetic():
    # Last input byte and EOF are distinct. An aligned end still needs a new block.
    assert 2**31 - 1 == 2147483647
    for x in (0, BLOCK - 1, BLOCK, N - 1, N, N + 1, N + 2**64):
        unit, instance, block, off = coordinates(1, 0, x)
        assert off < BLOCK and block * BLOCK + off == x
        assert coordinates(1, 0, x) != coordinates(1, 0, x+1)
        assert coordinates(1, 1, x) != coordinates(2, 1, x)
        assert coordinates(1, 1, x) != coordinates(1, 0, x)
    assert divmod(N, BLOCK) == (524288, 0)
    assert divmod(N-1, BLOCK) == (524287, 4095)
    assert ((N-1)//BLOCK + 1) * BLOCK == N
    assert len(PAIR) < 70 and len(NULL) < 100


def files(case):
    if case == "null":
        return {"main.adb": NULL}
    if case == "instances":
        return {"main.adb": INSTANCE}
    if case not in SMALL:
        raise ValueError(case)
    if case.startswith("col-"):
        length = 32765 + int(case.endswith("next"))
        pad = b" " * (length - len(PAIR))
    elif case.startswith("tabs-"):
        length = 32765 + int(case.endswith("next"))
        pad = b"\t" * ((length - len(PAIR)) // 8) + b" " * ((length - len(PAIR)) % 8)
    else:
        pad = b" " * 6
    # Both versions have an identifier crossing bytes 4095/4096 (zero based).
    n = BLOCK - 3 - BODY.index(b"procedure")
    prefix = b" " * (n-1) + b"\n"
    if case == "space":
        prefix = b"\t" + prefix[1:]
    elif case == "multiline":
        prefix += (b" " * 1023 + b"\n") * 64
    elif case.startswith("line-"):
        prefix = b"\n" * (int(case[5:]) - 6)
    body = prefix + BODY + pad + PAIR + END
    if case == "bad":
        body = body.replace(b"X + 1", b"X + 2", 1)
    return {"main.adb": CALL, "p.ads": SPEC, "p.adb": body}


def chunks(case, name):
    if case not in LARGE:
        yield files(case)[name]
        return
    assert name == "main.adb"
    # Short legal lines, no sparse-file zeroes and no high columns.
    length = N
    rows, tail = divmod(length - len(NULL), 1024)
    batches, last = divmod(rows, 1024)
    line = b" " * 1023 + b"\n"
    yield from repeat(line * 1024, batches)
    yield line * last + b" " * tail + NULL


def validate():
    arithmetic()
    a = files("split")["p.adb"]
    assert a[BLOCK-3:BLOCK+6] == b"procedure"
    assert SPEC.endswith(b"--unit boundary")
    for name in ("space", "bad"):
        b = files(name)["p.adb"]
        assert len(a) == len(b) and sum(x != y for x, y in zip(a, b)) == 1
    for case in LARGE:
        assert sum(map(len, chunks(case, "main.adb"))) == N
    for case in SMALL:
        if case.startswith(("col-", "tabs-")):
            line = files(case)["p.adb"].splitlines()[6]
            assert len(line.expandtabs()) == 32765 + int(case.endswith("next"))


if __name__ == "__main__":
    validate()
