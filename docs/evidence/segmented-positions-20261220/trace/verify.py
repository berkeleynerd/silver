"""Check retained source identities and optionally re-fetch the public comparison."""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile
import urllib.request

HERE = Path(__file__).resolve().parent
OLD = HERE.parents[1] / "unbounded-programs"
PINS = json.loads((HERE / "pins.json").read_bytes())
LIFE = OLD / "continuation-20261017/frontend-lifetimes"


def check(ok, context):
    if not ok:
        raise ValueError(context)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def archive_files(path, prefix):
    with tarfile.open(path) as archive:
        return {item.name[len(prefix):]: archive.extractfile(item).read()
                for item in archive if item.isfile() and item.name.startswith(prefix)}


def at(data, line, text):
    check(text.encode() in data.split(b"\n")[line - 1], f"line {line} lacks {text}")


def reader(files):
    at(files["types.ads"], 53, "type Int is range -2 ** 31 .. +2 ** 31 - 1")
    at(files["types.ads"], 148, "type Text_Ptr is new Int")
    at(files["types.ads"], 223, "subtype Source_Ptr is Text_Ptr")
    at(files["osint.adb"], 2709, "Len := Integer (File_Length (FD))")
    at(files["osint.adb"], 2720, "new Source_Buffer (Lo .. Hi)")
    at(files["sinput-l.adb"], 418, "Osint.Read_Source_File")
    at(files["sinput.adb"], 603, "Source_File_Index_Table (Int (S) / Source_Align)")


def retained():
    baseline = json.loads((LIFE / "complete-source-manifest.json").read_bytes())
    check(baseline["commit"] == PINS["gcc-16.1"]["commit"], "GCC release")
    files = {row["path"]: row["sha256"] for row in baseline["files"]}
    for path, value in PINS["gcc-16.1"]["files"].items():
        if path.startswith("gcc/ada/"):
            check(value == files[path.removeprefix("gcc/ada/")], path)
    gcc = archive_files(OLD / "feasibility-20261017/source-capacity/source-snapshots.tar.gz",
                        "upstream/")
    gcc.update(archive_files(LIFE / "selected-sources.tar.gz", "gcc/ada/"))
    for path, data in gcc.items():
        check(digest(data) == files[path if path in files else "libgnat/" + path], path)
    reader(gcc)
    same = {"gcc/ada/" + name: files[name] for name in
            ("types.ads", "sinput.adb", "sinput-l.adb", "osint.adb")}
    for key in ("gcc-release", "gcc-16", "gcc-darwin"):
        check(PINS[key]["files"] == same, key)
    check(PINS["gpr-26.2"]["files"] == PINS["gpr-retained"]["files"], "GPRbuild readers")
    spark = archive_files(OLD / "frontend-representation-20261017/toolchain/raw-evidence.tar.gz", "")
    info = json.loads(spark["spark-source-manifest.json"])
    check(info["pin"] == PINS["spark-fsf16"]["commit"], "SPARK snapshot")
    for entry in info["files"]:
        check(digest(spark["spark-source/" + entry["path"]]) == entry["sha256"], entry["path"])
    at(spark["spark-recipe.source"], 228, 'self.deps["gprbuild"]')
    at(spark["spark-source/gnat2why/Makefile"], 61, "cp -pf gnat_src/$$f obj-gnat2why")
    at(spark["spark-source/src/why/back_end.adb"], 184, "Opt.Disable_ALI_File := True")
    at(spark["spark-source/src/utils/errout_wrapper.adb"], 153, '"check_line", VC_Line')
    at(spark["spark-source/src/flow/flow_generated_globals-phase_1-write.adb"],
       50, "Unique_Name (E)")
    report = (HERE.parents[3] / "src/silver_library_reports.adb").read_bytes()
    at(report, 1333, "subtype Coordinate is Natural range 0 .. 99_999")
    for line in (1364, 3973):
        at(report, line, "Item.Last - Item.First < 5")
    print("Retained sources, recorded reader digest comparisons and Silver coordinate guards match.")


def read(url):
    with urllib.request.urlopen(url, timeout=30) as reply:
        data = reply.read(2_000_001)
        check(len(data) <= 2_000_000, url)
        return data


def public():
    count = 0
    for key, pin in PINS.items():
        root = pin["repository"] + "/" + pin["commit"]
        data = {}
        for path, expected in pin["files"].items():
            body = read("https://raw.githubusercontent.com/" + root + "/" + path)
            check(digest(body) == expected, root + "/" + path)
            data[path.removeprefix("gcc/ada/")] = body
            count += 1
        if key == "gpr-26.2":
            at(data["gpr/src/gpr-sinput.adb"], 473, "Len := Integer (File_Length (Source_File_FD))")
            for line in (8010, 8983):
                at(data["gpr/src/gpr-nmsc.adb"], line, "Sinput.Load_File")
            at(data["gpr/src/gpr-nmsc.adb"], 9111, "Load_Naming_Exceptions")
            at(data["gpr/src/gpr-nmsc.adb"], 9114, "Check_Object_Files")
            at(data["src/gprbuild-compile.adb"], 3622, "Initialize_Source_Record")
            at(data["gpr/src/gpr-util.adb"], 2366, "Sinput.Load_File")
        if key == "gcc-head":
            reader(data)
        if key == "gcc-16.1":
            at(data["gen_il-gen-gen_nodes.adb"], 57, "Sm (Sloc, Source_Ptr)")
            at(data["gen_il-gen.adb"], 1009, "Source_Ptr")
            at(data["gen_il-gen.adb"], 1012, "=> 32")
            at(data["sem_util.adb"], 30080, "function Unique_Name")
            at(data["lib-xref.adb"], 2385, "Int (Get_Logical_Line_Number (XE.Def))")
    idx = PINS["index"]
    url = f"https://api.github.com/repos/{idx['repository']}/git/trees/{idx['commit']}?recursive=1"
    tree = json.loads(read(url))
    check(tree["truncated"] is idx["truncated"] is False, "truncated Alire index")
    check(len(tree["tree"]) == idx["tree_entries"], "Alire tree size")
    names = [Path(item["path"]).name for item in tree["tree"]]
    for crate, versions in idx["versions"].items():
        check([name[len(crate)+1:-5] for name in names
               if name.startswith(crate + "-") and name.endswith(".toml")] == versions, crate)
    print(f"{count} pinned public files and {len(names)} Alire index entries checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="Check pinned sources against GitHub.")
    args = parser.parse_args()
    retained()
    if args.fetch:
        public()
