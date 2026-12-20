"""Export source positions from local Lean editor indexes as a compact offline aid."""
import json
import lzma
from pathlib import Path
import sys

checkout, lean_lib, output = map(Path, sys.argv[1:])
with lzma.open(output, "wt", preset=3) as out:
    for src in sorted((checkout/"proof/Silver").rglob("*.lean")):
        rel = src.relative_to(checkout/"proof")
        index = json.loads((lean_lib/rel.with_suffix(".ilean")).read_text())
        module = ".".join(rel.with_suffix("").parts)
        if index["module"] != module:
            raise ValueError(module)
        for name, pos in sorted(index["decls"].items()):
            print(module, name, *pos, file=out, sep="\t")
