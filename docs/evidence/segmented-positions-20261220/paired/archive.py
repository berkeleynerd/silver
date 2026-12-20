"""Retain original application reports, ALIs and portable control logs."""
from pathlib import Path
import json
import lzma
import re
import sys
from inputs import SMALL, LARGE
from runner import compare
from indexed import same
from loci import source, COLUMNS
from collision import application


def package(root, case, kind):
    folder = root/str(case)
    row = json.loads((folder/"run.json").read_text())
    if kind == "normal":
        assert compare(folder, case) == row["inputs"]
    elif kind == "indexed":
        assert same(folder, case) == row["sha256"]
    else:
        expected = source(case) if kind == "loci" else application(case == "wide")
        assert {f.name: f.read_bytes() for f in (folder/"src").iterdir()} == expected
    data = {}
    for pattern in ("*.json", "*.log", "obj/*.ali", "obj/gnatprove/*.ali", "obj/gnatprove/*.spark",
                    "obj/gnatprove/*.gnat-json", "obj/gnatprove/*/why3session.xml",
                    "diagnosis/*.log", "diagnosis/*.ali", "diagnosis/options.json",
                    "obj/p.adb.*gimple", "obj/gnatprove/data_representation/*.json",
                    "silver-*.spark", "obj/gnatprove/data_representation_generation.log"):
        for path in sorted(folder.glob(pattern)):
            if path.name.startswith("b__"):
                continue
            s = path.read_text(errors="replace")
            if path.name == "silver.log":
                s = re.sub(r"/[^\s]+?/program-[a-zA-Z0-9]+", "$PROGRAM", s)
            if path.suffix in (".log", ".gimple"):
                s = s.replace(str(folder), "$CASE")
                s = s.replace(str(root), "$ROOT")
                s = re.sub(r"/[^\s=]+?/[.]tools/linux-x86_64/", "$TOOLS/", s)
                s = re.sub(r"/tmp/GPR\.[0-9]+/", "$GPR/", s)
                if case in LARGE:
                    # Keep coordinates. Omit the debug printer's character previews.
                    s = "".join(x for x in s.splitlines(keepends=True) if "10 chars" not in x)
            assert "/home/" not in s and "/tmp/silver" not in s, path
            data[str(path.relative_to(folder))] = s
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lead, scratch, dest = map(Path, sys.argv[1:])
    controls, large = lead/"controls", scratch/"large"
    tools = (controls/"tools.json").read_bytes()
    assert (large/"tools.json").read_bytes() == tools
    records = {"tools": json.loads(tools)}
    for case in SMALL + LARGE:
        records[case] = package(controls if case in SMALL else large, case, "normal")
    records["indexed-tools"] = json.loads((scratch/"indexed/tools.json").read_bytes())
    for kind, root, cases in (("indexed", scratch/"indexed", ("null", "signed")),
                              ("loci", lead/"loci", COLUMNS),
                              ("collision", lead/"collision", ("close", "wide"))):
        records[kind] = {str(c): package(root, c, kind) for c in cases}
    dest.write_bytes(lzma.compress(json.dumps(records, sort_keys=True).encode()))
