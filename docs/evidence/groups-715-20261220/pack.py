"""Collect #715 journals, original selected reports and observed results."""
import json
import lzma
from pathlib import Path
import sys

from copies import BASE, HERE

sys.path.insert(0, str(BASE))
import collect

BUILDS = ("control", "before", "after")
TESTS = ("test", "nested")
FOCUS = {
    "model": ("Openings_Model", 230),
    "openings": ("Read_Openings", 235),
    "mark": ("Group_Mark_Step", 805),
    "markmodel": ("Group_Mark_Model", 856),
    "groups": ("Group_Contains", 865),
    "expression": ("Expression_Step", 2606),
    "group": ("Read_Group", 1934),
    "relation": ("Relation_Operand_At", 5494),
    "tail": ("Expression_Tail", 2695),
    "at": ("Expression_At", 2762),
    "indexed": ("Indexed_At", 2081),
    "call": ("Read_User_Call", 7651),
}


def capture(lab, registry):
    runs, results, proof = {}, {}, {}
    for k in (*BUILDS, *TESTS, *FOCUS, "lean"):
        log = lab/(k+".log")
        row = collect.journal(lab, registry, log, task="#715")
        runs[k] = row
        print(k, row["run"], round(row["seconds"],2), round(row["tool_seconds"],2))
        if k in FOCUS:
            proof[k] = collect.reports(lab, lab/k/"obj/explore/groups/gnatprove")
        elif k in TESTS:
            rows = json.loads((lab/k/"results.json").read_text())
            lines = log.read_text().splitlines()[2:]
            assert lines == [f"{group} {n} {size} {obs}" for group,n,_,size,_,obs in rows]
            results[k] = rows
            for b in BUILDS:
                assert row["inputs"][f"$LAB/{b}/bin/openings"] == collect.digest(lab/b/"bin/openings")
    lean = (lab/"lean.log").read_text().splitlines()[2:]
    for name in ("OpeningBytes715","OpeningProof715","AxiomAudit"):
        assert name+" "+collect.digest(lab/"lean/Silver"/(name+".lean")) in [s.strip() for s in lean]
    data = dict(runs=runs, results=results, proof=proof, lean=lean)
    text = json.dumps(data,sort_keys=True).replace(str(lab.parent),"$SHARED")
    assert "/home/" not in text
    return lzma.compress(text.encode())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    work, registry, output = map(Path, sys.argv[1:])
    output.write_bytes(capture(work, registry))
