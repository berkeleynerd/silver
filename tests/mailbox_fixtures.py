"""Replay both original declaration orders from the Linux #602 probes."""

from copy import deepcopy
import gzip
import hashlib
import json
from pathlib import Path

PACKET = Path(__file__).resolve().parents[1] / "docs/evidence/integrated-mailbox-602-20261218"
RECORDS = json.loads((PACKET / "records.json").read_text())
ORDERS = ("producer", "consumer")
PACKAGE = "protected_example~1"


def blob(digest):
    data = gzip.decompress((PACKET / "blobs" / (digest + ".gz")).read_bytes())
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"corrupt mailbox fixture {digest}")
    return data


def units(order):
    files = RECORDS[order]["inputs"]
    return tuple(blob(files[f"cases/{order}-production-io/src/{name}"]).decode("ascii")
                 for name in ("protected_example.ads", "protected_example.adb", "main.adb"))


def replay(order, directory):
    sources = []
    spec, body, main = units(order)
    for name, text in zip(("main.adb", "protected_example.ads", "protected_example.adb"), (main, spec, body)):
        path = directory / name
        path.write_bytes(text.encode("ascii"))
        sources.append(path)
    reports = directory / "reports"
    for name, digest in RECORDS[order]["reports"].items():
        path = reports / name
        if reports.resolve() not in path.resolve().parents:
            raise ValueError(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(blob(digest))
    return tuple(sources), reports


def invalid_reports(order):
    original = json.loads(blob(RECORDS[order]["reports"][PACKAGE + ".spark"]))
    ids = {v["name"]: int(k) for k, v in original["entities"].items()}
    producer, consumer = (ids["Protected_Example." + n] for n in ("Producer", "Consumer"))
    for i, row in enumerate(original["proof"]):
        if row["entity"] not in (producer, consumer):
            continue
        for mutation in ("remove", "duplicate", "reassign"):
            data = deepcopy(original)
            checks = data["proof"]
            if mutation == "remove":
                del checks[i]
            elif mutation == "duplicate":
                checks.append(checks[i])
            else:
                checks[i]["entity"] = consumer if row["entity"] == producer else producer
            yield f"{mutation} witness {i}", data
    for i, claim in enumerate(original["assumptions"]):
        if claim["claim"]["arg"] not in (producer, consumer):
            continue
        for j, ref in enumerate(claim["assumptions"]):
            data = deepcopy(original)
            del data["assumptions"][i]["assumptions"][j]
            yield f"missing reference {i}/{j}", data
            if ref["arg"] == ids["Ada.Real_Time.Clock"]:
                data = deepcopy(original)
                peer, = (c for c in data["assumptions"] if c["claim"]["arg"] == consumer
                         and c["claim"]["predicate"] == claim["claim"]["predicate"])
                peer["assumptions"].append(ref)
                yield f"consumer clock {i}/{j}", data


def ali_controls(order):
    rows = blob(RECORDS[order]["reports"][PACKAGE + ".ali"]).splitlines(keepends=True)
    for i, row in enumerate(rows):
        fields = row.split()
        if fields[:1] != [b"GG"] or len(fields) < 3:
            continue
        worker = fields[2] in (b"protected_example__producerTK", b"protected_example__consumerTK")
        # A flow scope mentions its worker but creates no instance, edge or effect.
        # Keep both edits as positive controls for that distinction.
        if worker or fields[1] in (b"EK_SYNCHRONIZED", b"EK_MAX_QUEUE_LENGTH"):
            valid = fields[1] == b"EK_FLOW_SCOPE"
            label = f"{fields[1].decode()} at {i}"
            yield valid, f"missing {label}", b"".join(rows[:i] + rows[i+1:])
            yield valid, f"duplicate {label}", b"".join(rows[:i] + [row] + rows[i:])
            if worker and not valid:
                alternate = (b"protected_example__consumerTK" if b"producer" in fields[2]
                             else b"protected_example__producerTK")
                wrong = row.replace(fields[2], alternate, 1)
                yield False, f"reassign {label}", b"".join(rows[:i] + [wrong] + rows[i+1:])
        if fields[1] == b"EK_SYNCHRONIZED":
            wrong = row.replace(b"protected_example__consumer", b"protected_example__producer")
            yield False, "wrong synchronized set", b"".join(rows[:i] + [wrong] + rows[i+1:])
        if fields[1:3] == [b"EK_GLOBALS", b"protected_example__consumerTK"]:
            wrong = row.replace(b"proper_input 1 protected_example__gate ",
                                b"proper_input 1 ada___ada__real_time__clock_time ")
            assert wrong != row
            yield False, "consumer clock input", b"".join(rows[:i] + [wrong] + rows[i+1:])
