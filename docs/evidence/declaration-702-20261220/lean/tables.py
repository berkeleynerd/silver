"""Check the four fixed token tables against the retained #689 input."""

from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

if not __debug__:
    raise SystemExit("Enable assertions")

HERE = Path(__file__).resolve().parent
EVIDENCE = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parents[1]
NATIVE = EVIDENCE / "declaration-702-20261220/native/src"
FAMILY = EVIDENCE / "main-capacity-689-20261220/family.py"


def contents(path):
    data = path.read_bytes()
    print(sha256(data).hexdigest(), path.name)
    return data.decode()


def ada_table(kind, spec, body):
    """Read the literal arms and two conditional arms of Word."""
    slots = dict(re.findall(r"(\w+_Slot)\s+: constant Slot := (\d+);", spec))
    assert slots == {"Procedure_Slot": "23", "Formal_Slot": "25"}
    branches = body.split("(case I is", 1)[1].split(");", 1)[0].strip()
    table = {}
    for arm in branches.split(","):
        keys, term = arm.strip().removeprefix("when ").split(" =>")
        term = term.strip()
        if term.startswith("("):
            test = re.fullmatch(r'\(if Kind in ([\w |]+) then "(\w+)" else "(\w+)"\)', term)
            kinds, yes, no = test.groups()
            item = yes if kind in kinds.split(" | ") else no
        else:
            item = json.loads(term)
        for key in keys.split(" | "):
            slot = int(slots.get(key, key))
            assert slot not in table
            table[slot] = item
    assert set(table) == set(range(1, 67))
    return [table[i] for i in range(1, 67)]


def lean_table(kind, model):
    """Read the two name equations and literal token list."""
    bindings = {}
    for symbol, name in (("p", "routineName"), ("f", "formalName")):
        equations = model.split("def " + name + " :", 1)[1].split("\n\n", 1)[0]
        arms = re.findall(r'^  \| (\w+ \| \w+) => "(\w+)"$', equations, re.M)
        value, = [v for keys, v in arms if kind in keys.split(" | ")]
        bindings[symbol] = value
    definition = model.split("def tokens (k : Template) : List Word :=", 1)[1]
    table = definition.split("].map ascii", 1)[0].strip()
    header, items = table.split("[", 1)
    assert header.split() == "let p := routineName k let f := formalName k".split()
    return [bindings[t] if t in bindings else json.loads(t)
            for t in (x.strip() for x in items.split(","))]


contents(FAMILY)
src = runpy.run_path(str(FAMILY))["source"](1).decode("ascii")
base = re.findall(r"[A-Za-z0-9_]+|:=|\.\.|[^ \t\r\n]", src.lower())
assert len(base) == 66 and "".join(base) == "".join(src.lower().split())
spec = contents(NATIVE / "defining.ads")
body = contents(NATIVE / "defining.adb")
model = contents(HERE / "Defining.lean")
kinds = ("Update_X", "Update_Sum", "Step_X", "Step_Sum")
assert "type Template is (" + ", ".join(kinds) + ");" in spec
variants = [k[0].lower() + k[1:].replace("_", "") for k in kinds]
assert "def choices : List Template := [" + ", ".join(variants) + "]" in model
for ada, lean in zip(kinds, variants, strict=True):
    procedure, formal = ada.lower().split("_")
    names = {"update": procedure, "x": formal}
    expected = [names.get(t, t) for t in base]
    assert ada_table(ada, spec, body) == expected == lean_table(lean, model)
    print(ada, lean, "66 tokens agree")
