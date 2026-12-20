"""Read exact comparison results and both sized literal test adapters."""
import json
from pathlib import Path
import subprocess
import sys

from compare import exercise

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    work, control, initial, refined, before, after = map(Path, sys.argv[1:])
    results = {}
    for name, binary in (("initial", before), ("refined", after)):
        res = subprocess.run([binary, name], cwd=work, capture_output=True, timeout=15)
        assert res.returncode == 0 and not res.stderr, (name, res.stderr)
        results[name] = res.stdout.decode("ascii")
        print(results[name], flush=True)
    results["comparison"] = exercise(work, control, initial, refined)
    (work / "results.json").write_text(json.dumps(results, sort_keys=True) + "\n")
    print({k: v for k, v in results["comparison"].items() if k != "rows"})
