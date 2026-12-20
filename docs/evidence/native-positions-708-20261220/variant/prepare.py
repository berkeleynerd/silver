"""Materialize the #708 standalone reader experiment in a new directory."""

import argparse
from collections import Counter
from difflib import unified_diff
from hashlib import sha256
import json
from pathlib import Path


# Silver units actually linked into #705 read_table on Linux.
UNITS = (
    "application_units", "array_bindings", "function_bindings", "integer_image",
    "integer_literals", "length_intervals", "names", "output_lexical",
    "output_profile", "package_bindings", "path_facts", "procedure_bindings",
    "profile", "scalar_expressions", "scalar_literals", "scalars", "static_tasks",
)
SPEC_ONLY = {"integer_image", "path_facts", "scalars"}
EVIDENCE = Path("docs/evidence")
INPUT_HASH = "8392bbd1fef5bfe044d110e081f9bf1681e0975e4ebc26b49c082e8d2b1b22ee"
PROFILE = "src/silver_output_profile.adb"
ADAPTER = "test/read_table.adb"
BOUND = "Fixture_Max_Length"
TEXT = "Text'Length in 1 .. Max_Source_Length"
APPLICATION = "   --  Application parsing keeps byte offsets in the shared pool while every"


def sources():
    files = {"proof/silver_proof_containers.gpr": Path("proof/silver_proof_containers.gpr")}
    for name in UNITS:
        for ext in (["ads"] if name in SPEC_ONLY else ["ads", "adb"]):
            path = f"src/silver_{name}.{ext}"
            files[path] = Path(path)
    harness = EVIDENCE / "public-table-705-20261220/native"
    files["harness.gpr"] = harness / "harness.gpr"
    files[ADAPTER] = harness / "read_table.adb"
    for issue, name in [("report-match-699", "spelling"), ("declaration-702", "defining")]:
        for ext in ("ads", "adb"):
            leaf = f"{name}.{ext}"
            files["test/" + leaf] = EVIDENCE / f"{issue}-20261220/native/src" / leaf
    return files


# Only text in the standalone reader and its shared helpers. Package
# Valid_Name is an executable predicate used e.g. by Head_Hidden.
DOMAINS = {
    "array_bindings.ads": 7,
    "function_bindings.ads": 3,
    "integer_literals.adb": 8,
    "integer_literals.ads": 2,
    "names.adb": 5,
    "names.ads": 5,
    "output_lexical.ads": 20,
    "output_profile.adb": 193,
    "package_bindings.ads": 1,
    "procedure_bindings.ads": 3,
    "scalar_expressions.adb": 3,
    "scalar_expressions.ads": 8,
    "scalar_literals.adb": 8,
    "scalar_literals.ads": 2,
}


def transform(originals, control):
    files = {key: value.splitlines(keepends=True) for key, value in originals.items()}
    edits = []

    def edit(file, kind, old, new, count=1, stop=None):
        lines = files[file]
        indexes = [i for i, line in enumerate(lines[:stop]) if old in line]
        if len(indexes) != count or any(lines[i].count(old) != 1 for i in indexes):
            raise ValueError(f"Expected {count} matches in {file} for {old!r}")
        for i in indexes:
            before = lines[i]
            after = before.replace(old, new)
            edits.append(dict(file=file, category=kind, line=i + 1,
                              before=before.rstrip("\n"), after=after.rstrip("\n")))
            lines[i] = after

    # Keep the output schema and all existing assertions in both adapters.
    use = "   use type Tables.Metadata;"
    check = "            pragma Assert (P.Count = 1 and P.Formal_First = 1);"
    edit(ADAPTER, "effect visibility", use, use + "\n   use type Tables.Effect_Summary;")
    edit(ADAPTER, "effect assertion", check,
         check + "\n            pragma Assert (P.Effects = Tables.No_Effects);")
    if not control:
        base = "   Max_Source_Length : constant Positive := 4_096;"
        edit("src/silver_profile.ads", "fixture ceiling", base,
             base + f"\n   {BOUND} : constant Positive := 4_265;")
        for leaf, count in DOMAINS.items():
            file = "src/silver_" + leaf
            stop = files[file].index(APPLICATION + "\n") if file == PROFILE else None
            shared_name = leaf == "package_bindings.ads"
            name = "Silver_Profile." + BOUND if shared_name else BOUND
            kind = "shared name predicate" if shared_name else "reader text domain"
            edit(file, kind, TEXT, TEXT.replace("Max_Source_Length", name), count, stop)

        for name in ("integer_literals", "scalar_literals", "output_lexical"):
            old = "subtype Literal_Position is Natural range 0 .. Max_Source_Length + 1;"
            edit(f"src/silver_{name}.ads", "zero or position", old,
                 old.replace("Max_Source_Length", BOUND))
        positive = "subtype Cursor is Positive range 1 .. Max_Source_Length + 1;"
        edit("src/silver_output_lexical.ads", "positive cursor", positive,
             positive.replace("Max_Source_Length", BOUND))
        # This field borrows the source position subtype for a counter.
        edit(PROFILE, "freeze depth", "Depth : Literal_Position;",
             "Depth : Natural range 0 .. Max_Source_Length + 1;")
        for kind, text in [
            ("normalization domain", "Pre => Source'Length <= Max_Source_Length"),
            ("form model", "(if Source'Length in 1 .. Max_Source_Length"),
            ("form guard", "if Source'Length = 0 or else Source'Length > Max_Source_Length"),
        ]:
            edit(PROFILE, kind, text, text.replace("Max_Source_Length", BOUND))
        guard = "S'Length in 1 .. Silver_Profile.Max_Source_Length"
        edit(ADAPTER, "adapter guard", guard, guard.replace("Max_Source_Length", BOUND))
    return ({key: "".join(value) for key, value in files.items()},
            sorted(edits, key=lambda x: (x["file"], x["line"])))


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def prepare(repo, work, control):
    paths = sources()
    originals = {key: (repo / path).read_bytes().decode("utf-8") for key, path in paths.items()}
    # Sort by source path as in sha256sum on a sorted input list.
    listing = "".join(f"{digest(originals[key])}  {path}\n"
                      for key, path in sorted(paths.items(), key=lambda item: str(item[1])))
    if digest(listing) != INPUT_HASH:
        raise ValueError("The #705 reader or harness inputs differ from the reviewed file set")
    result, edits = transform(originals, control)
    diff = []
    files = {}
    for key in sorted(paths):
        before, after = originals[key], result[key]
        files[key] = dict(origin=str(paths[key]), original=digest(before), built=digest(after))
        diff.extend(unified_diff(before.splitlines(keepends=True), after.splitlines(keepends=True),
                                 fromfile="a/" + key, tofile="b/" + key))
    counts = dict(sorted(Counter(edit["category"] for edit in edits).items()))
    manifest = dict(control=control, inputs=INPUT_HASH, files=files, counts=counts, edits=edits)
    work.mkdir()
    for key, data in result.items():
        path = work / key
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data.encode("utf-8"))
    (work / "changes.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    (work / "changes.diff").write_text("".join(diff), encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="new workspace with existing parent")
    parser.add_argument("repo", type=Path, nargs="?", default=Path(__file__).resolve().parents[4])
    parser.add_argument("--control", action="store_true", help="keep all Silver sources unchanged")
    args = parser.parse_args()
    prepare(args.repo, args.work, args.control)
