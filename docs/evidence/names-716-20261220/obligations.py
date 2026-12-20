"""Compare the selected #667 and #708 native checks and their direct assumptions."""
import json
import lzma
from pathlib import Path
import sys

from materialize import HERE, PRIVATE, check, digest

REPORTS = {
    "silver_procedure_bindings.spark": ("Lookup", "Lookup_Model", "Valid_Metadata",
                                        "Append", "Append_Formal", "Unit_Uses"),
    "silver_output_lexical.spark": ("Equal_Name", "Valid_Name_State"),
    "silver_profile.spark": ("Lowercase",),
    "silver_scalars.spark": ("Is_Empty",),
}
NATIVE = HERE.parent / "line-input-667-20261219/native.json"


def facts(key, doc):
    names = {int(i): e["name"] for i, e in doc["entities"].items()}
    result = {}
    for short in REPORTS[key]:
        i, = [int(i) for i in doc["spark"] if names[int(i)].split(".")[-1] == short]
        name = names[i]
        check(name.lower() == key.split(".")[0] + "." + short.lower(), name)
        rows = {}
        for section in ("flow", "proof"):
            selected = []
            for row in doc[section]:
                if row["entity"] != i:
                    continue
                check(row["severity"] == "info" and row["how_proved"] ==
                      ("flow" if section == "flow" else "prover"), row)
                if section == "proof":
                    check(row["check_tree"] and all(not branch["transformations"] and
                          any(attempt["result"] == "Valid" for attempt in branch["proof_attempts"].values())
                          for branch in row["check_tree"]), row)
                selected.append([row.get(k) for k in ("rule", "file", "line", "col",
                                                      "check_file", "check_line", "check_col")])
            rows[section] = sorted(selected)
        claims = []
        for claim in doc["assumptions"]:
            if claim["claim"]["arg"] == i:
                dependencies = sorted([names[a["arg"]], a["predicate"]] for a in claim["assumptions"])
                claims.append([claim["claim"]["predicate"], dependencies])
        result[name] = dict(rows, assumptions=sorted(claims))
    return result


def collect(directory):
    record = json.loads(NATIVE.read_bytes())
    check(directory.parent.name == record["run"], "production run")
    selected = {}
    for key in REPORTS:
        file = directory / key
        check(digest(file) == record["reports_sha256"][key], key)
        selected.update(facts(key, json.loads(file.read_bytes())))
    return selected


def compare(selected):
    archive = json.loads(lzma.decompress((PRIVATE / "records.json.xz").read_bytes()))
    refined = archive["proof"]["refined"]
    rows = {}
    for key in REPORTS:
        if key in refined:
            rows.update(facts(key, json.loads(refined[key])))
    check(len(rows) == 8 and len(selected) == 10, "focused coverage")
    for name, entry in rows.items():
        check(entry == selected[name], f"site or assumption mismatch at {name}")
    check(set(selected) - set(rows) == {"Silver_Scalars.Is_Empty", "Silver_Profile.Lowercase"},
          "external to focused run")
    return {section: sum(len(e[section]) for e in rows.values()) for section in
            ("flow", "proof", "assumptions")}


def offline():
    return compare(json.loads((HERE / "production.json").read_bytes()))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        selected = collect(Path(sys.argv[1]))
        compare(selected)
        print(json.dumps(selected, sort_keys=True, separators=(",", ":")))
    else:
        print(offline())
