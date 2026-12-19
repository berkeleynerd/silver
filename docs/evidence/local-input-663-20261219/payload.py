"""Run the #661 isolated payload comparison under dev.py tool on Linux."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT, FIXTURE, OUT = (Path(x).resolve() for x in sys.argv[1:4])
sys.path.insert(0, str(FIXTURE))
from measure import digest, live_source, measure, OPTIONS
from play import check, read_reply
from review import reports

TOOLS = ROOT / ".silver/linux-x86_64"
SILVER = TOOLS / "compiler/bin/silver"
PROVER = TOOLS / "image-tools/bin/gnatprove"
SIZES = (16, 64, 128)
SHORT = "unlock iron door"
LONG = "unlock door with key"
RUNTIME = ("silver_io.ads", "silver_io.adb", "silver_output_libc.ads")
BASE = json.loads((FIXTURE / "results.json").read_bytes())["key-live"]


def sources(size):
    original = (FIXTURE / "key.adb").read_text(encoding="ascii")
    blank = 'Line : String := "' + ' '*16 + '";'
    game = original.replace(blank, blank.replace(' '*16, ' '*size))
    target = 'elsif N = 6 and then Line (1 .. 6) = "unlock" then'

    def alias(name):
        n = len(name)
        return game.replace(target,
            'elsif (N = 6 and then Line (1 .. 6) = "unlock")\n'
            f'           or else (N = {n} and then Line (1 .. {n}) = "{name}") then')

    def control(script):
        return live_source(script, "Silver_IO").replace("Silver_IO.Read_Line (Line, N, Status);", "null;")

    controls = {"baseline": control(game), "alias": control(alias(SHORT)),
                "long": control(alias(LONG)), "proposed": live_source(alias(SHORT), "Silver_IO")}
    files = {"main.adb": live_source(alias(SHORT), "Console").encode("ascii"),
             "probe.gpr": (FIXTURE / "probe.gpr").read_bytes()}
    files.update({name: (ROOT / "src" / name).read_bytes() for name in RUNTIME})
    for name in ("console.ads", "console.adb"):
        raw = (FIXTURE / name).read_text(encoding="ascii")
        files[name] = re.sub(r"\b(16|64)\b", lambda m: str(size if m[0] == "16" else size + 48),
                             raw).encode("ascii")
    for name, content in files.items():
        if name in RUNTIME or name == "probe.gpr" or (size == 16 and name != "main.adb"):
            check(BASE["sha256"][name] == digest_bytes(content), name)
    return files, {name: value.encode("ascii") for name, value in controls.items()}


def digest_bytes(content):
    from hashlib import sha256
    return sha256(content).hexdigest()


def admission(path, expect):
    run = subprocess.run([SILVER, "check", path], capture_output=True, timeout=5)
    check(not run.stderr and ((run.returncode, run.stdout) == (0, b"Accepted: silver.\n")
          if expect else run.returncode == 2 and run.stdout.startswith(b"Rejected:")), run)
    code = re.sub(rb'"[^"]*"|--[^\n]*|/=', b'', path.read_bytes())
    check(not re.search(rb'[&+*/-]|\b(?:abs|mod|rem)\b', code, re.I), "operator")
    return {"bytes": path.stat().st_size, "sha256": digest(path), "accepted": expect}


def prepare(size):
    work = OUT / str(size)
    work.mkdir()
    tests = work / "controls"
    tests.mkdir()
    files, controls = sources(size)
    for name, content in files.items():
        (work / name).write_bytes(content)
    for name, content in controls.items():
        (tests / (name + ".adb")).write_bytes(content)
    summary = {name: admission(tests / (name + ".adb"),
                  name != "proposed" and (name != "long" or size >= len(LONG))) for name in controls}
    summary["live"] = admission(work / "main.adb", False)
    (work / "admission.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(size, {k: (v['bytes'], v['accepted']) for k, v in summary.items()}, flush=True)


def run(size):
    work = OUT / str(size)
    project = work / "probe.gpr"
    proof = measure([PROVER, "-P", project, *OPTIONS], work / "proof.log")
    build = measure(["gprbuild", "-P", project, "-p", "-j1", "-cargs:Ada", "-gnatdM"], work / "build.log")
    capture = {"proof": proof, "build": build}
    (work / "capture.json").write_text(json.dumps(capture, indent=2) + "\n")
    print(size, capture, flush=True)


def exercise(binary, size):
    limit = size + 48
    long_reply = b"Too long\n" if size < len(LONG) else b"Unknown\n"
    cases = {
        "empty-stream": (b"", b""),
        "empty-line": (b"\nlook\n", b"Unknown\nHall\n"),
        "printable-boundaries": (b" ~\nlook\n", b"Unknown\nHall\n"),
        "raw-nonprintable": (b"look\r\nlook\x00\nlook\xff\nlook\n", b"Unknown\n"*3 + b"Hall\n"),
        "long-phrase": (LONG.encode()+b"\nlook\n", long_reply+b"Hall\n"),
        "exact": (b"take key".ljust(size, b" ")+b"\ninventory\n", b"Unknown\nEmpty\n"),
        "one-over": (b"take key".ljust(size+1, b" ")+b"\ninventory\n", b"Too long\nEmpty\n"),
        "partial": (b"x"*size, b"Incomplete\n"),
        "overlong-eof": (b"x"*(size+1), b"Too long\n"),
        "last-lf": (b"x"*(limit-1)+b"\nlook\n", b"Too long\nHall\n"),
        "late-lf": (b"x"*limit+b"\nlook\n", b"Input limit\n"),
        "suffix": (b"x"*limit+b"take key\ninventory\n", b"Input limit\n"),
        "turn-limit": (b"look\n"*17, b"Hall\n"*16),
    }
    for label, (payload, expected) in cases.items():
        p = subprocess.run([binary], input=payload, capture_output=True, timeout=3)
        check((p.returncode, p.stdout, p.stderr) == (0, expected, b""), (label, p))
    with subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as p:
        try:
            for command, reply in [("look", "Hall"), ("go north", "Locked"), ("inventory", "Empty"),
                                   (SHORT, "Need key"), ("take key", "Taken"), ("inventory", "Key"),
                                   (SHORT, "Opened"), ("go north", "Moved"), ("look", "Tower")]:
                p.stdin.write(command.encode()+b"\n")
                read_reply(p, reply.encode()+b"\n")
            check(p.communicate(timeout=3) == (b"", b"") and p.returncode == 0, "alternating EOF")
        finally:
            if p.poll() is None:
                p.kill()
    source = os.open(".", os.O_RDONLY | os.O_DIRECTORY)
    try:
        p = subprocess.run([binary], stdin=source, capture_output=True, timeout=3)
        check((p.returncode, p.stdout, p.stderr) == (0, b"Read error\n", b""), p)
    finally:
        os.close(source)
    return [*cases, "alternating", "read-error"]


def verify(size):
    work = OUT / str(size)
    files, controls = sources(size)
    for name, content in files.items():
        check((work / name).read_bytes() == content, name)
    for name, content in controls.items():
        check((work / "controls" / (name + ".adb")).read_bytes() == content, name)
    path = work / "obj/explore/gnatprove"
    binary = work / "bin/main"
    artifacts = [*(work / k for k in files), *path.glob("*.spark"), path / "gnatprove.sarif",
                 path / "gnatprove.out", work / "proof.log", work / "build.log", binary]
    result = reports(path, False)
    result.update(json.loads((work / "capture.json").read_bytes()))
    result.update(admission=json.loads((work / "admission.json").read_bytes()),
                  passed=exercise(binary, size), attempts=size + 48, payload=size,
                  sha256={p.name: digest(p) for p in artifacts})
    print(size, result["by_unit"], result["why3_goals"], len(result["passed"]), flush=True)
    return result


if __name__ == "__main__":
    check(len(os.sched_getaffinity(0)) == 1 and len(SHORT) == 16, "preflight")
    check(digest(SILVER) == BASE["silver"] and digest(PROVER) == BASE["gnatprove"], "tool digest")
    for size in SIZES:
        prepare(size)
    for size in SIZES:
        run(size)
    data = {"silver": digest(SILVER), "gnatprove": digest(PROVER), "cases": [verify(n) for n in SIZES]}
    (OUT / "results.json").write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
