"""Replay the three Linux scalar-worker producer runs and their negative controls."""
from copy import deepcopy
import gzip
import hashlib
import json
from pathlib import Path

PACKET = Path(__file__).resolve().parents[1] / "docs/evidence/scalar-workers-619-20261218"
RECORDS = json.loads((PACKET / "records.json").read_text())
PACKAGE = "protected_example~1"


def blob(digest):
    data = gzip.decompress((PACKET / "blobs" / (digest + ".gz")).read_bytes())
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"corrupt scalar worker fixture {digest}")
    return data


def units(case):
    inputs = RECORDS[case]["inputs"]
    return tuple(blob(inputs["src/" + name]).decode("ascii")
                 for name in ("protected_example.ads", "protected_example.adb", "main.adb"))


def replay(case, directory):
    spec, body, main = units(case)
    paths = []
    for name, text in (("main.adb", main), ("protected_example.ads", spec), ("protected_example.adb", body)):
        paths.append(directory / name)
        paths[-1].write_bytes(text.encode("ascii"))
    reports = directory / "reports"
    for name, digest in RECORDS[case]["reports"].items():
        path = reports / name
        if reports.resolve() not in path.resolve().parents:
            raise ValueError(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(blob(digest))
    return tuple(paths), reports


def invalid_reports(case, *, with_work_orders=True):
    original = json.loads(blob(RECORDS[case]["reports"][PACKAGE + ".spark"]))
    ids = {v["name"].split(".")[-1]: int(k) for k, v in original["entities"].items()}
    for section in ("flow", "proof"):
        for index, record in enumerate(original[section]):
            if record["severity"] != "info":
                continue
            for mutation in ("delete", "duplicate", "move", "owner", "unproved"):
                # An isolated .spark reader sees only emitted scalar checks.
                # Distinguishing a deletion from producer elimination, or
                # determining multiplicity, needs the matching Why job.
                if (not with_work_orders and mutation in {"delete", "duplicate"}
                        and record["rule"] in {"VC_RANGE_CHECK", "VC_OVERFLOW_CHECK"}):
                    continue
                data = deepcopy(original)
                rows = data[section]
                if mutation == "delete":
                    del rows[index]
                elif mutation == "duplicate":
                    rows.append(rows[index])
                elif mutation == "move":
                    rows[index]["col"] += 1
                elif mutation == "owner":
                    rows[index]["entity"] = ids["Feeder"] if record["entity"] == ids["Worker"] else ids["Worker"]
                else:
                    rows[index]["severity"] = "medium"
                yield f"{section} {index} {mutation}", data
    for i, claim in enumerate(original["assumptions"]):
        data = deepcopy(original)
        del data["assumptions"][i]
        yield f"missing claim {i}", data
        for j, _ in enumerate(claim["assumptions"]):
            data = deepcopy(original)
            del data["assumptions"][i]["assumptions"][j]
            yield f"missing reference {i}/{j}", data


def ali_controls(case):
    raw = blob(RECORDS[case]["reports"][PACKAGE + ".ali"])
    rows = raw.splitlines(keepends=True)
    for i, row in enumerate(rows):
        if not row.startswith(b"GG ") or row.startswith(b"GG EK_FLOW_SCOPE"):
            continue
        yield False, f"delete row {i}", b"".join(rows[:i] + rows[i + 1:])
        yield False, f"duplicate row {i}", b"".join(rows[:i] + [row] + rows[i:])
    direct, = (r for r in rows if r.startswith(b"GG EK_DIRECT_CALLS protected_example__workerTK "))
    fields = direct.split()
    assert fields[3] == b"3" and len(fields) == 7
    for j in range(4, 7):
        yield False, f"repeat target {j}", raw.replace(direct, direct.replace(fields[j], fields[4 + (j - 3) % 3]))
    yield True, "unordered targets", raw.replace(direct, b" ".join(fields[:4] + fields[4:][::-1]) + b"\n")
    lock, = (r for r in rows if r.startswith(b"GG EK_LOCKING_CALL protected_example__workerTK "))
    yield False, "wrong first acquisition", raw.replace(lock, lock.replace(b"__take", b"__claim"))
    yield False, "lock before call", raw.replace(lock, b"").replace(direct, lock + direct)
    for old, new in ((b"ENTRY_CALLS 1 protected_example__gate__take", b"ENTRY_CALLS 0"),
                     (b"E_FUNCTION FALSE", b"E_PROCEDURE TRUE"),
                     (b"refined_output 1 protected_example__gate", b"refined_output 1 protected_example__worker")):
        assert old in raw
        yield False, old.decode(), raw.replace(old, new, 1)
