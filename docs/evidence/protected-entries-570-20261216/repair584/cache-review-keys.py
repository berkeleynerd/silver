"""Read the preserved Linux #584 workspace. Print a compact cache comparison as JSON.

Use python3 -B cache-review-keys.py /path/to/entries-419 from this evidence directory.
This reads the native files left in place by the complete managed run. It does
not run GNATprove, modify those files or establish a live trace of cache reads.
"""
from collections import Counter
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("run without Python optimization")
root = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path.cwd()
here = Path(__file__).resolve().parent
reports = root / ".silver/linux-x86_64/compiler/obj/gnatprove"
old = root / "docs/evidence/protected-entries-570-20261216/delivery"
gnatwhy3 = (
    "gnatwhy3 --timeout 60 --steps 0 --ce-steps 0 --memlimit 4000 "
    "--prover cvc5,z3,altergo --proof per_check --counterexample on "
    "--giant-step-rac on --rac-prover cvc5 --warn-prover cvc5 "
    "--ce-timeout 10 --entity "
)
args = "".join(gnatwhy3.split()).encode("ascii")
# Reproduce the wrapper's outer keys as described for Silver #531.
# SHA-1 is the wrapper's lookup format. The review digests use SHA-256.
def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("ascii")


def window(record):
    return tuple(datetime.fromisoformat(record["timing"][key]).timestamp()
                 for key in ("start_utc", "finish_utc"))


def tree(row):
    kind = row["rule"] if "rule" in row else row["check_kind"]
    return (kind, sha256(canonical(row["check_tree"])))


def find_reply(data):
    # The entity handle belongs to GNATwhy3, separate from the .spark row
    # number. This finite search suffices for this recorded input only.
    prefix = hashlib.sha1(b"salt")
    prefix.update(data)
    prefix.update(args)
    for entity in range(1, 150001):
        key = prefix.copy()
        key.update(str(entity).encode("ascii"))
        name = key.hexdigest()
        if name in entries:
            return entity, cache / name
    raise AssertionError("missing GNATwhy3 reply for " + order.name)


prior = read(old / "native-full-inventory.json")
current = read(here / "native-full-inventory.json")
comp = read(here / "session-comparison.json")
summary = comp["summary"]
assert prior["run"] == summary["prior_run"] == "20261216T033516-864e3dfe0e15"
assert current["run"] == summary["run"] == "20261216T202341-4e4ee65c8fe6"
assert current["revision"] == summary["revision"] == "d9a37489c5eb2cb34a57b4a814607324b8d492df"
a, b = window(prior)
s, e = window(current)
path = reports / "proof-provenance.json"
assert sha256(path.read_bytes()) == current["receipts"][path.name]
manifest = read(path)
assert manifest["mode"] == "full" and manifest["complete"] is True
assert manifest["reports_sha256"] == current["reports_sha256"]
options = ["-U", "--mode=all", "--report=all", "--warnings=error",
           "--checks-as-errors=on", "--level=2", "--prover=cvc5,z3,altergo",
           "--timeout=60", "--memlimit=4000"]
policy = sha256(json.dumps(options).encode("ascii"))
lock = ".silver/linux-x86_64/toolchain/alire/alire.lock"
lock_hash = sha256((root / lock).read_bytes())
assert manifest["inputs_sha256"][lock] == lock_hash
cache = root / ".silver/linux-x86_64/proof-cache/gnatprove" / ("policy-" + policy) / lock_hash
assert manifest["command"] == ["gnatprove", "-P", "../../../silver.gpr", *options,
                               "-j", "6", "--memcached-server=file:" + str(cache),
                               "-f", "-XSILVER_HOST=linux-x86_64"]
entries = set(os.listdir(cache))
assert sha256(canonical(comp["orders"])) == summary["order_inventory_sha256"]
assert sha256(canonical(comp["pairs"])) == summary["pair_inventory_sha256"]
assert set(comp["orders"]) == {f.name for f in reports.glob("*.gnat-json")}

report_rows, edited_rows = Counter(), Counter()
for name, expected in manifest["reports_sha256"].items():
    src = reports / name
    assert sha256(src.read_bytes()) == expected
    if src.suffix != ".spark":
        continue
    doc = read(src)
    for row in doc["proof"]:
        report_rows[tree(row)] += 1
        if src.stem in {"silver", "silver_catalogue"}:
            owner = doc["entities"][f" {row['entity']}"]["name"].lower()
            edited_rows[owner, tree(row)] += 1

keys = {}
orders, proofs, raw, edited_raw = Counter(), Counter(), Counter(), Counter()
for name, expected in sorted(comp["orders"].items()):
    order = reports / name
    data = order.read_bytes()
    assert s <= order.stat().st_mtime <= e and sha256(data) == expected
    entity, reply = find_reply(data)
    assert reply.name not in keys
    data = reply.read_bytes()
    record = json.loads(data)
    assert record["entity"] == entity
    keys[reply.name] = (name, entity, sha256(data))
    when = reply.stat().st_mtime
    if s <= when <= e:
        age = "current run"
    elif a <= when <= b:
        age = "prior run"
    else:
        assert when < a
        age = "before prior run"
    state = comp["pairs"].get(order.stem, {}).get("state", "no XML")
    orders[age, state] += 1
    for row in record["results"]:
        assert row["result"] is True
        proofs[age, state] += 1
        raw[tree(row)] += 1
        if order.stem.split("__")[0] in {"silver", "silver_catalogue"}:
            owner = order.stem.replace("__", ".").lower()
            edited_raw[owner, tree(row)] += 1
    if order.stem == "silver_catalogue__bytes":
        example = dict(order=name, key=reply.name, entity=entity, rows=len(record["results"]))

assert len(keys) == summary["fresh_work_orders"] == 1191
assert raw == report_rows and sum(raw.values()) == current["proof"]
assert edited_raw == edited_rows and sum(edited_rows.values()) == 260
print(json.dumps(dict(
    prior=prior["run"], run=current["run"], revision=current["revision"],
    policy_sha256=policy, lock_sha256=lock_hash, salt="salt", arguments_before_entity=gnatwhy3,
    orders=len(keys), matched_proof_rows=sum(raw.values()),
    matched_edited_unit_rows_with_owner=sum(edited_raw.values()),
    maximum_matched_entity=max(v[1] for v in keys.values()),
    reply_inventory_sha256=sha256(canonical(keys)),
    example=example,
    inventory=[dict(reply_mtime=age, session_pair=state, orders=n, proofs=proofs[age, state])
               for (age, state), n in sorted(orders.items())],
    scope="Compared order bytes and outer reply results with the complete report check trees. "
          "No live trace of reads or individual solver executions."
), indent=2))
