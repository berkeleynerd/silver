"""Replay the offline inventory from retained indexes and a matching checkout."""
import json
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
tree = Path(sys.argv[1]).resolve()
records = tree/"docs/evidence/line-input-667-20261219"
evidence = json.loads((here/"reconciliation.json").read_text())
for key, name in [("native","native.json"), ("lean","lean-complete.json")]:
    if sha256((records/name).read_bytes()).hexdigest() != evidence[key]["receipt"]:
        raise ValueError(name)
with tempfile.TemporaryDirectory() as tmp:
    for script in ("inventory.py", "graph.py"):
        subprocess.run([sys.executable, "-B", here/script, tree, tmp],check=True)
    for result in sorted(Path(tmp).iterdir()):
        if result.read_bytes() != (here/result.name).read_bytes():
            raise ValueError(f"Inventory mismatch in {result.name}")
print("Offline source recount and witness replay matched.")
