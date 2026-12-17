"""Original clock worker inputs and indexed reports from the Linux #586 probes."""

from copy import deepcopy
import gzip
import hashlib
import json
from pathlib import Path

PACKET = Path(__file__).resolve().parents[1] / "docs/evidence/periodic-workers-586-20261217"
RECORDS = json.loads((PACKET / "records.json").read_text())
ACCEPTED = tuple(key for key, record in RECORDS.items() if "reports" in record)


def blob(digest):
    data = gzip.decompress((PACKET / "blobs" / (digest + ".gz")).read_bytes())
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"corrupt periodic fixture {digest}")
    return data


def originals(case="guarded"):
    files = RECORDS[case]["inputs"]
    spec, = (name for name in files if name.endswith(".ads") and not name.startswith("silver_"))
    return {name: blob(files[name]) for name in ("main.adb", spec, spec[:-1] + "b")}


def replay(case, directory):
    sources = []
    for name, content in originals(case).items():
        path = directory / name
        path.write_bytes(content)
        sources.append(path)
    reports = directory / "reports"
    for name, digest in RECORDS[case]["reports"].items():
        path = reports / name
        if reports.resolve() not in path.resolve().parents:
            raise ValueError(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(blob(digest))
    return tuple(sources), reports


def invalid_reports():
    record = RECORDS["guarded"]["reports"]
    package = json.loads(blob(record["protected_example~1.spark"]))
    ranges = [i for i, item in enumerate(package["proof"]) if item["rule"] == "VC_RANGE_CHECK"]
    assert len(ranges) == 5
    for index in ranges:
        for change in ("missing", "duplicate", "displaced", "message", "mismatched", "owner", "rule"):
            data = deepcopy(package)
            item = data["proof"][index]
            if change == "missing":
                data["proof"].pop(index)
            elif change == "duplicate":
                data["proof"].append(item)
            elif change == "displaced":
                item["col"] += 1
                item["check_col"] = item["col"]
            elif change == "message":
                item["message"]["text"] = "overflow check proved"
            elif change == "mismatched":
                item["check_col"] += 1
            elif change == "owner":
                item["entity"] = 4
            else:
                item["rule"] = "VC_OVERFLOW_CHECK"
            yield f"{index} {change}", data
    for i, entity in package["entities"].items():
        if not entity["name"].startswith("Ada.Real_Time."):
            continue
        for field in ("line", "file", "coverage", "missing"):
            data = deepcopy(package)
            location = data["entities"][i]["sloc"][0]
            if field == "line":
                location["line"] += 1
            elif field == "file":
                location["file"] = "protected_example.ads"
            elif field == "coverage":
                data["spark"][i] = "all"
            else:
                del data["entities"][i]
            yield f"external {i} {field}", data
    for i, item in enumerate(package["assumptions"]):
        if item["claim"]["arg"] != 1:
            continue
        for target in range(4, 10):
            data = deepcopy(package)
            edges = data["assumptions"][i]["assumptions"]
            edges[:] = [edge for edge in edges if edge["arg"] != target]
            yield f"missing dependency {i} {target}", data
        data = deepcopy(package)
        edges = data["assumptions"][i]["assumptions"]
        edges.append(edges[-1])
        yield f"duplicate reference {i}", data


def invalid_ali():
    raw = blob(RECORDS["guarded"]["reports"]["protected_example~1.ali"])
    rows = raw.splitlines(keepends=True)
    for prefix in (
        b"EK_DIRECT_CALLS protected_example__producerTK", b"EK_PROOF_DEPENDENCIES protected_example__producerTK",
        b"EK_GLOBALS protected_example__producerTK", b"EK_REMOTE_STATES", b"EK_PREDEF_INIT_ENTITIES",
        b"EK_VOLATILES", b"EK_SYNCHRONIZED", b"EK_LOCKING_CALL", b"EK_TASK_INSTANCE",
    ):
        row, = (line for line in rows if line.startswith(b"GG " + prefix + b" "))
        yield f"missing {prefix}", raw.replace(row, b"")
        yield f"duplicate {prefix}", raw.replace(row, row + row)
        if b"ada___ada__real_time__" in row:
            yield f"other state {prefix}", raw.replace(row, row.replace(b"__real_time__", b"__real_fake__", 1))
