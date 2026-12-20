"""Drop or corrupt one piece of evidence in a fresh copy and require detection."""
import json
from pathlib import Path
import shutil
import sys
import tempfile
import xml.etree.ElementTree as ET

from audit import check


def exercise(measured, destination):
    assert __debug__
    for change in ("range", "split", "trivial", "fallback", "formula", "steps"):
        case = "state-32-whole" if change == "fallback" else "fan-8-whole"
        with tempfile.TemporaryDirectory(dir=destination) as tmp:
            root = Path(tmp) / case
            shutil.copytree(measured / case, root)
            check(root)
            report = root / "obj/explore/measure/gnatprove"
            if change in ("range", "split"):
                path = report / "p.spark"
                data = json.loads(path.read_text())
                if change == "range":
                    data["proof"].pop()
                else:
                    data["proof"][0]["check_tree"].pop()
                path.write_text(json.dumps(data))
            elif change in ("trivial", "fallback"):
                path = report / "p__update/why3session.xml"
                data = ET.parse(path)
                split = data.find(".//transf")
                goal = split.find("goal")
                if change == "trivial":
                    split.remove(goal)
                else:
                    goal.remove(next(p for p in goal.findall("proof") if p.find("result").get("status") == "valid"))
                data.write(path)
            elif change == "formula":
                path = next((root / "capture").glob("*.smt2"))
                path.write_text(path.read_text().replace("(+ ", "(- "))
            else:
                path = next((root / "capture").glob("*.out"))
                path.write_text(path.read_text().replace("resourceUnitsUsed = ", "resourceUnitsUsed = 1"))
            try:
                check(root)
            except AssertionError:
                print("Detected", change)
            else:
                raise RuntimeError("Undetected change " + change)


if __name__ == "__main__":
    exercise(*map(Path, sys.argv[1:]))
