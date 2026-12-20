"""Freeze a path-normalized selection of one set of Linux experiments."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LIBS = {"silver_io.adb", "silver_io.ads", "silver_arguments.ads",
        "silver_arguments.adb", "silver_runtime.ads", "silver_output_libc.ads"}
RUNS = {"controls": ("bfc27dbdd1", ["base"]),
        "matrix": ("00b89b8db5", ["edge", "four", "below", "twice", "over", "unsafe"]),
        "isolated": ("5a9b2b5383", ["three"]),
        **{f"path{n}": ("486afeb9ce", ["three"]) for n in (811, 812, 1097, 1098)}}


def digest(data):
    return sha256(data).hexdigest()


@cache
def file_hash(path):
    return digest(path.read_bytes())


def record(root, group, registry):
    commit, cases = RUNS[group]
    log = (root/(group+".log")).read_text()
    rid = re.search(r"^Managed run: (\S+)", log, re.M)[1]
    events = list(map(json.loads, (registry/rid/"events.jsonl").read_text().splitlines()))
    first, last = events[0], events[-1]
    assert first["task"] == "#689" and first["workers"] == 4
    assert first["cpu_affinity"] == [4, 5, 6, 7] and first["host"] == "linux-x86_64"
    assert last["event"] == "finished" and last["outcome"] == "success"
    assert all(e["run_id"] == rid for e in events)
    prep, = [e for e in events if e["event"] == "prepared"]
    checkout = Path(first["worktree"]["resolved"])
    inputs = {}
    for name, value in prep["inputs"]["inputs_sha256"].items():
        path = Path(name)
        if path.is_relative_to(ROOT):
            key = str(path.relative_to(ROOT))
            data = subprocess.check_output(["git", "show", commit+":"+key], cwd=ROOT)
            actual = digest(data)
        else:
            key = name.replace(str(checkout), "$HOST").replace(str(root), "$LAB")
            actual = file_hash(path)
        assert actual == value, name
        inputs[key] = value
    meta = dict(run=rid, revision=commit, started=first["utc"], ended=last["utc"],
                seconds=last["duration_seconds"], inputs=inputs,
                tools={k:v["sha256"] for k,v in prep["inputs"]["tools"].items()})
    print(group, rid, "checked", len(inputs), "inputs", flush=True)
    return meta, {n: capture(root/group/n, checkout) for n in cases}


def trace(folder, clean, temp):
    """Retain the input projection for selected execs, never process environments."""
    counts = Counter()
    processes = []
    for f in sorted(folder.glob("calls.*")):
        raw = f.read_text()
        execs = re.findall(r'^execve\("([^"]+)", (\[.*\]), .* = 0$', raw, re.M)
        if not execs:
            continue
        program, args = execs[-1]
        name = Path(program).name
        counts[name] += 1
        if name not in {"gnatprove", "gprbuild", "gnat1", "gnat2why", "gnatwhy3",
                        "cvc5", "gprbind", "gnatbind", "ld", "spark_report"}:
            continue
        if name in {"gnat1", "gnat2why"} and "/main.adb" not in args:
            continue
        if name == "gnatwhy3" and "main__update.gnat-json" not in args:
            continue
        if name == "cvc5" and "_main-T-" not in args:
            continue
        reads = re.findall(r'^open(?:at)?\(.*O_RDONLY.* = \d+<([^>]+)>$', raw, re.M)
        suffixes = (".gpr", ".cgpr", ".ads", ".adb", ".TMP", ".ali", ".spark",
                    ".gnat-json", ".smt2", ".bexch", ".o", ".a", ".xml")
        loads = [clean(n) for n in reads if n.endswith(suffixes)]
        row = dict(name=name, program=clean(program), sha256=file_hash(Path(program)),
                   args=clean(args), reads=loads)
        if name == "gnatbind" and temp:
            row["missing_mapping"] = [clean(n) for n in re.findall(
                r'^newfstatat\(.*?, "([^"]+/GNAT-TEMP-000005\.TMP)", .* = -1 ENOENT ', raw, re.M)]
        if name == "gprbuild":
            row["stats"] = [[clean(n), int(v)] for n,v in re.findall(
                r'^fstat\(\d+<([^>]+)>, .*st_size=(\d+),.* = 0$', raw, re.M)
                if n.endswith((".gpr", ".TMP", "/main.adb"))]
            row["sample"] = {}
            for n,b in row["stats"]:
                if n.endswith(".TMP") and temp:
                    path = folder.parent/"sample"/Path(n).parent.name/Path(n).name
                    data = path.read_bytes()
                    assert len(data) == b and data.startswith(b"--  This gpr configuration file")
                    row["sample"][n] = dict(text=clean(data.decode()), sha256=digest(data))
            if temp and "-gnatdM" in args:
                mapping, = re.findall(
                    r'^openat\(.*O_WRONLY.* = \d+<([^>]+/GNAT-TEMP-000005\.TMP)>$', raw, re.M)
                relative = Path(mapping).relative_to(temp)
                data = (folder.parent/"sample"/relative).read_bytes()
                row["mapping"] = dict(path=clean(mapping), length=len(mapping.encode()),
                                      tail=mapping[1000:],
                                      text=clean(data.decode()), sha256=digest(data))
        processes.append(row)
    return dict(counts=counts, processes=processes)


def capture(folder, checkout):
    stats = json.loads((folder/"stats.json").read_text())
    original = (folder/"main.adb").read_bytes()
    log = (folder/"compile.log").read_text()
    row = dict(source=original.decode(), stats={k:v for k,v in stats.items()
               if k not in ("argv", "execute")}, log=log)
    if stats["exit"] != 0:
        return row
    exe = Path(re.search(r"^Executable: (.+)$", log, re.M)[1])
    work = exe.parent.parent
    assert work.parent == checkout/".silver/linux-x86_64"
    assert original == (work/"main.adb").read_bytes()
    assert {p.name for p in work.glob("*.ad?")} == LIBS | {"main.adb"}
    assert all((work/n).read_bytes() == (ROOT/"src"/n).read_bytes() for n in LIBS)
    temp = None
    if (folder.parent/"sample").exists():
        temp = max((p for p in (folder.parent/"tmp").rglob("*") if p.is_dir()),
                   key=lambda p: len(str(p)), default=folder.parent/"tmp")
        # GPR subdirectories are ephemeral. The roots have only d and p components.
        if folder.parent.name == "isolated":
            temp = folder.parent/"tmp"
    def clean(text):
        if temp:
            text = text.replace(str(temp), "$TEMP")
        text = text.replace(str(work), "$CASE").replace(str(checkout), "$HOST")
        return text.replace(str(folder), "$SOURCE")
    r = work/"obj/gnatprove"
    selected = [*r.glob("*.spark"), r/"gnatprove.out", r/"gnatprove.sarif", r/"why3.conf",
                r/"main__update.gnat-json", r/"main__update/why3session.xml",
                work/"program.gpr", work/"obj/main~1.bexch", work/"obj/main~1.ali",
                work/"obj/b__main~1.ali", work/"obj/b__main~1.adb", work/"obj/b__main~1.ads"]
    files = {f.name:clean(f.read_text()) for f in selected}
    assert (folder/"execute.log").read_bytes() == b""
    manifest = {str(p.relative_to(work)):[p.stat().st_size, file_hash(p)]
                for p in sorted(work.rglob("*")) if p.is_file()}
    row.update(log=clean(log), files=files, manifest=manifest, execute=stats["execute"]["exit"],
               temp_len=len(bytes(temp)) if temp else 4, host_len=len(bytes(checkout)),
               case_len=len(bytes(work)))
    if list(folder.glob("calls.*")):
        row["trace"] = trace(folder, clean, temp)
    if temp:
        row["tasks"] = {p.name:p.read_text() for p in sorted(
            (folder.parent/"sample").glob("why_*_main-T-*.smt2"))}
    return row


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    root, registry, dest = map(Path, sys.argv[1:])
    results = {k: record(root, k, registry) for k in RUNS}
    data = json.dumps(results, sort_keys=True, ensure_ascii=True).encode()
    if b"/home/" in data:
        raise ValueError(re.findall(rb'.{0,30}/home/.{0,110}',data)[:3])
    dest.write_bytes(lzma.compress(data))
