"""Offline timing comparison for #373. Reads only the five recorded deliveries."""
import json
from datetime import datetime, timedelta
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
JOURNALS = {
    418: "static-tasks-547-20261215/delivery/runs.json",
    419: "protected-entries-570-20261216/delivery/runs.json",
    420: "periodic-workers-586-20261217/delivery/runs.json",
    421: "integrated-mailbox-602-20261218/delivery/mailbox-runs.json",
    615: "scalar-workers-619-20261218/delivery/scalar-runs.json",
}
ZERO = timedelta()
INTERVAL = timedelta(hours=5)


def clock(delta):
    hours, rest = divmod(round(delta.total_seconds()), 3600)
    minutes, seconds = divmod(rest, 60)
    return f"{hours}:{minutes:02d}:{seconds:02d}"


def load(path):
    rows = json.loads(path.read_text())
    for row in rows:
        row["start"] = datetime.fromisoformat(row["started"])
        row["end"] = datetime.fromisoformat(row["finished"]) if row.get("finished") else None
        if row["end"] is None:
            assert row["status"] == "interrupted"
        else:
            assert row["end"] >= row["start"]
    return rows


def full_attempts(rows):
    return [
        r for r in rows
        if r["kind"] == "prove" and r["scope"] == ["compiler"] and r["mode"] == "full"
    ]


def compare():
    gaps, failures, managed, starts = [], [], [], []
    opportunities = []
    previous = None
    seen = set()
    print("issue records full-attempts final-workers gap gap-inside-final-run")
    for issue, name in JOURNALS.items():
        path = ROOT / name
        rows = load(path)
        for row in rows:
            assert row["run_id"] not in seen
            seen.add(row["run_id"])
        if previous:
            assert previous < min(row["start"] for row in rows)
        full = full_attempts(rows)
        starts.extend(r["start"] for r in full)
        for attempt in full:
            if attempt["status"] != "failure":
                continue
            receipt = json.loads(path.with_name("first-full-failed.json").read_text())
            assert attempt["run_id"] == receipt["run"]
            check, = receipt["failed"]
            assert check["rule"] == "VC_POSTCONDITION"
            assert check["check_file"] == "silver_output_profile.adb"
            assert (check["check_line"], check["check_col"]) == (9699, 27)
            assert check["unproved_status"]["time"]
            failures.append(attempt["end"] - attempt["start"])
            managed.append(timedelta(seconds=receipt["managed_seconds"]))
        inventory = json.loads(path.with_name("native-full-inventory.json").read_text())
        final, = [r for r in full if r["status"] == "success"]
        assert final["run_id"] == inventory["run"] and final["end"]
        other_end = max(r["end"] for r in rows if r != final and r["end"])
        gap = final["end"] - other_end
        assert gap >= ZERO
        gaps.append(gap)
        overlap = final["end"] - max(final["start"], other_end)
        # Counterfactual: two sequential one-hour preparation tasks already
        # eligible, divisible and using one CPU. Outside work, RAM and I/O unknown.
        assert 1 <= final["workers"] == len(set(final["cpu_affinity"])) <= 8
        if final["workers"] < 8:
            opportunities.append(min(overlap, timedelta(hours=2)))
        print(issue, len(rows), len(full), final["workers"], clock(gap), clock(overlap))
        previous = final["end"]

    gross = sum(opportunities, ZERO)
    cost = len(opportunities) * timedelta(minutes=30)
    print("hypothetical overlap", clock(gross), "after 30 min cost per window", clock(gross - cost))
    starts.sort()
    print("records", len(seen), "median gap", clock(median(gaps)))
    print("failed full attempts", len(failures), "timestamp span total", clock(sum(failures, ZERO)),
          "managed time", clock(sum(managed, ZERO)))
    print("full starts", len(starts), "within five hours of next",
          sum(b - a <= INTERVAL for a, b in zip(starts, starts[1:])))


def three_increments():
    rows = load(ROOT / JOURNALS[615])
    # A timing proxy, not a verdict on admission, readiness or coverage.
    marks = {}
    for task in ("#617", "#618", "#619"):
        last = max((r for r in rows if r["task"] == task and r["end"]), key=lambda r: r["end"])
        assert last["status"] == "success"
        marks[task] = last["end"]
    start, ready = min(marks.values()), max(marks.values())
    attempt, = full_attempts(rows)
    actual = attempt["start"]
    assert start + INTERVAL < ready <= actual < start + 2 * INTERVAL
    print("last dated finishes", sorted((t.isoformat(), k) for k, t in marks.items()))
    print("first tick misses", [k for k, t in marks.items() if t > start + INTERVAL])
    print("actual wait", clock(actual - ready), "next tick wait", clock(start + 2 * INTERVAL - ready))
    print("extra delay for intact group", clock(start + 2 * INTERVAL - actual))


if __name__ == "__main__":
    compare()
    three_increments()
