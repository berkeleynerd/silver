"""Compare one pilot transcript with the fixed requirement. No prover runs here."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from variants import sources

# Chosen before writing the program, in db01cd622a. Changes need a new comparison.
RULE = "262dd7f82fe52dc42f8e62e3615827d64803db792889649640caf11416899378"
# Frozen output from the managed pilot. This detects drift only.
CAPTURE = "b5c9007c3f862abccdc362a73f5148869915dd0ef2e191196eff48f2bbf3b2d4"
REPORTS = {"main~1.spark", "silver_io.spark", "silver_arguments.spark",
           "silver_output_libc.spark", "silver_runtime.spark", "gnatprove.sarif"}
FILES = REPORTS | {"main.adb", "program.gpr", "main", "silver_runtime.ads",
                   "silver_output_libc.ads", "silver_io.ads", "silver_io.adb",
                   "silver_arguments.ads", "silver_arguments.adb"}


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON field")
    return obj


def compare(rule, stdout):
    cases = rule["examples"]
    lines = stdout.splitlines()
    results = {key: {"tested": 0, "differences": []} for key in rule["clauses"]}
    for owner, row in zip(rule["domain"]["owners"], cases["expected_by_owner"], strict=True):
        for player, expected in zip(cases["claimants"], row, strict=True):
            if not lines:
                raise ValueError("incomplete transcript")
            before, claimant, after = map(int, lines.pop(0).split(","))
            if (before, claimant) != (owner, player):
                raise ValueError("unexpected input or order")
            clause = "retain" if owner else "grant" if player in rule["eligible"] else "refuse"
            results[clause]["tested"] += 1
            if after != expected:
                results[clause]["differences"].append(
                    {"owner": owner, "claimant": player, "expected": expected, "observed": after})
    if lines:
        raise ValueError("unexpected extra output")
    return results


def reference():
    raw = Path(__file__).with_name("observations.json").read_bytes()
    if sha256(raw).hexdigest() != CAPTURE:
        raise ValueError("reference capture changed")
    return json.loads(raw, object_pairs_hook=unique)


def assess(requirement, observations):
    rule = json.loads(requirement, object_pairs_hook=unique)
    if sha256(requirement).hexdigest() != RULE:
        frozen = Path(__file__).with_name("requirement.json").read_bytes()
        if sha256(frozen).hexdigest() != RULE:
            raise ValueError("reference requirement changed")
        prior = json.loads(frozen)
        changed = [k for k in sorted(prior.keys() | rule.keys())
                   if k not in rule or k not in prior or rule[k] != prior[k]]
        fields = ", ".join(changed) or "encoding or formatting"
        raise ValueError(f"requirement changed ({fields}), review before comparing")
    evidence = json.loads(observations, object_pairs_hook=unique)
    original = reference()
    if evidence.keys() != original.keys() or evidence["tools"] != original["tools"]:
        raise ValueError("changed platform, tools, policy or observation fields")
    runs = evidence["applications"]
    variants = dict(sources())
    if runs.keys() != variants.keys() or runs.keys() != original["applications"].keys():
        raise ValueError("application inventory changed")
    fingerprint = sha256(observations).hexdigest()
    receipt = {
        "capture": "reference" if fingerprint == CAPTURE else "different capture, origin unchecked",
        "requirement_sha256": RULE, "requirement": rule, "tools": evidence["tools"],
        "observations_sha256": fingerprint,
        "automatic_checks": "Silver compile and native audit as reported by the collector",
        "behavior": "Observed examples only", "functional_proof": "not attempted",
        "applications": {},
    }
    for label, source in variants.items():
        run = runs[label]
        prior = original["applications"][label]
        if run.keys() != prior.keys() or run["audit"] != prior["audit"]:
            raise ValueError(f"{label}: changed audit coverage or observation fields")
        files = run["sha256"]
        if files.keys() != FILES or not all(re.fullmatch("[0-9a-f]{64}", v) for v in files.values()):
            raise ValueError(f"{label}: incomplete evidence inventory")
        if sha256(source).hexdigest() != files["main.adb"]:
            raise ValueError(f"{label}: stale source")
        changed = sorted(k for k in FILES if files[k] != prior["sha256"][k])
        if set(changed) - REPORTS - {"main"}:
            raise ValueError(f"{label}: changed runtime or project")
        receipt["applications"][label] = {
            "source_sha256": files["main.adb"], "changed_artifacts": changed,
            "transcript_changed": run["stdout"] != prior["stdout"],
            "checks": compare(rule, run["stdout"])}
    return receipt


def summary(receipt):
    print(receipt["automatic_checks"], f'({receipt["capture"]})')
    print("Behavioral examples only. No proof of the pickup rule.")
    for label, app in receipt["applications"].items():
        checks = app["checks"]
        total = sum(c["tested"] for c in checks.values())
        errors = [(name, d) for name, c in checks.items() for d in c["differences"]]
        print(f"{label:16} {total - len(errors):2}/{total} matched")
        if app["transcript_changed"]:
            print("  Transcript differs from the reference")
        if app["changed_artifacts"]:
            print("  Different artifacts", ", ".join(app["changed_artifacts"]))
        for clause, d in errors:
            print(f"  {clause} ({d['owner']}, {d['claimant']})"
                  f" expected {d['expected']}, observed {d['observed']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("observations", type=Path)
    parser.add_argument("--requirement", type=Path, default=Path(__file__).with_name("requirement.json"))
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        receipt = assess(args.requirement.read_bytes(), args.observations.read_bytes())
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        if args.json:
            print(json.dumps({"comparison": "inconclusive", "reason": str(exc)}))
            raise SystemExit(2)
        parser.error(f"inconclusive comparison ({exc})")
    if args.json:
        print(json.dumps(receipt, indent=2))
    else:
        summary(receipt)
