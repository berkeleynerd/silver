"""Package selected data from the original #693 Linux workspaces and run registry."""
from pathlib import Path
import json
import lzma
import re
import sys

from trials import DIRECT, FRESH, ROOT, inputs
from collect import capture, digest, file_hash


def run_meta(root, registry, group):
    run = (root/(group+".log")).read_text().split()[2]
    events = [json.loads(s) for s in (registry/run/"events.jsonl").read_text().splitlines()]
    start, end = events[0], events[-1]
    assert all(e["run_id"] == run for e in events)
    assert start["task"] == "#693" and start["host"] == "linux-x86_64"
    assert start["workers"] == 4 and start["cpu_affinity"] == [4,5,6,7]
    assert end["event"] == "finished" and end["outcome"] == "success"
    host = Path(start["worktree"]["resolved"])
    prep, = [e["inputs"] for e in events if e["event"] == "prepared"]
    stamps = [e["monotonic_ns"] for e in events if e.get("phase") == "native-tool"]
    assert len(stamps) == 2
    hashes = {}
    for key,sha in prep["inputs_sha256"].items():
        assert file_hash(Path(key)) == sha, key
        k = key.replace(str(ROOT), "$REPO").replace(str(host), "$HOST")
        if k.endswith("/trace-tool/usr/bin/strace"):
            k = "$LAB/strace"
        assert k not in hashes
        hashes[k] = sha
    return host, dict(run=run, inputs=hashes, duration=end["duration_seconds"],
                      tool_seconds=(stamps[1]-stamps[0])/1e9,
                      tools={k:v["sha256"] for k,v in prep["tools"].items()})


def lookups(folder, host, row):
    """Path argument and result through last companion or first Main open."""
    work = Path(re.search(r"^Executable: (.+)$", (folder/"compile.log").read_text(), re.M)[1]).parents[1]
    temp = max((p for p in (folder.parent/"tmp").rglob("*") if p.is_dir()),
               key=lambda p: len(bytes(p)))
    assert len(bytes(temp)) == row["temp_len"]
    records = []
    for f in sorted(folder.glob("calls.*")):
        raw = f.read_text()
        exes = re.findall(r'^execve\("([^"]+)", .* = 0$', raw, re.M)
        if not exes or Path(exes[-1]).name not in ("gnatprove","gprbuild"):
            continue
        parent = Path(exes[-1]).name == "gnatprove"
        stop = "$CASE/silver_runtime.ads" if parent else "$CASE/main.adb"
        stream, files = [], {}
        for line in raw.splitlines():
            match = re.match(r'^(access|openat|newfstatat|readlink|readlinkat|chdir)\([^"]*"([^"]+)"', line)
            if not match:
                continue
            op, name = match.groups()
            outcome = re.search(r' = (?:-1 (\w+)|\d+)', line)
            assert outcome and not line[match.end():].startswith("..."), line[:100]
            result = outcome[1] or "ok"
            path = name.replace(str(work), "$CASE").replace(str(temp), "$TEMP").replace(str(host), "$HOST")
            path = path.replace(str(folder.parent), "$TRIAL")
            path = re.sub(r"GPR\.\d{7}(?=/|$)", "GPR.PID", path)
            if (op == "openat" and result == "ok" and path.startswith("$HOST/")
                    and path.endswith((".xml",".ent","/system.ali"))):
                files[path] = [Path(name).stat().st_size, file_hash(Path(name))]
            if path.startswith("/home"):
                path = "$EXTERNAL/"+digest(path.encode())
            stream.append([op,path,result])
            if op == "openat" and result == "ok" and path == stop and "O_RDONLY" in line:
                break
        else:
            raise AssertionError(stop)
        records.append(dict(pid=f.name.split(".")[1], name=Path(exes[-1]).name,
                            executable=file_hash(Path(exes[-1])), files=files, events=stream))
    return records


def direct(folder, args):
    work = folder/"project"
    for name,data in inputs(*args).items():
        assert data == (work/name).read_bytes()
    def clean(text):
        return text.replace(str(work), "$CASE")
    stats = {k:json.loads(clean((folder/(k+".json")).read_text())) for k in ("prove","build","execute")}
    logs = {k:clean((folder/(k+".log")).read_text()) for k in stats}
    rep = work/"obj/gnatprove"
    selected = [*rep.glob("*.spark"), rep/"gnatprove.out", rep/"gnatprove.sarif",
                rep/"main__update.gnat-json", rep/"main__update/why3session.xml",
                work/"main.adb",work/"program.gpr"]
    manifest = {str(f.relative_to(work)):[f.stat().st_size,file_hash(f)]
                for f in sorted(work.rglob("*")) if f.is_file()}
    return dict(stats=stats, logs=logs, manifest=manifest,
                files={f.name:clean(f.read_text()) for f in selected})


def pack(root, registry):
    results = {}
    for group in ("fresh","direct"):
        host, meta = run_meta(root,registry,group)
        print(group,meta["run"],len(meta["inputs"]),"input hashes",flush=True)
        rows = {}
        if group == "fresh":
            for name in FRESH:
                folder = root/group/name/"base"
                row = capture(folder,host)
                row["lookups"] = lookups(folder,host,row)
                rows[name] = row
        else:
            for name,args in DIRECT.items():
                rows[name] = direct(root/group/name,args)
        results[group] = [meta,rows]
    env = [json.loads(s) for s in (root/"env.jsonl").read_text().splitlines()]
    results["samples"] = [e for e in env if e["name"] in ("gnatprove","gprbuild")]
    data = json.dumps(results,sort_keys=True).encode()
    if b"/home/" in data:
        raise ValueError(re.findall(rb'.{0,30}/home/.{0,85}',data)[:2])
    return lzma.compress(data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    root, registry, dest = map(Path, sys.argv[1:])
    dest.write_bytes(pack(root, registry))
