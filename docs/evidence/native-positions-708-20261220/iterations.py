"""List all registered Linux #708 runs, including intermediate failures."""
import json
from pathlib import Path
import sys


def history(registry, task):
    rows = []
    for log in sorted(registry.glob("20261220T*/events.jsonl")):
        with log.open() as f:
            start = json.loads(next(f))
            if start["task"] != task:
                continue
            events = [json.loads(line) for line in f]
        end = events[-1]
        assert end["event"] == "finished" and start["event"] == "started"
        times = [r["monotonic_ns"] for r in events if r.get("phase") == "native-tool"]
        rows.append(dict(run=log.parent.name,workers=start["workers"],affinity=start["cpu_affinity"],
                         seconds=end["duration_seconds"],outcome=end["outcome"],
                         tool_seconds=(times[1]-times[0])/1e9 if len(times)==2 else None))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(history(Path(sys.argv[1]), "#708"), indent=2))
