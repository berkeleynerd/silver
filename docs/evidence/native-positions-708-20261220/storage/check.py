"""Compare exact native outputs with spans computed on the original bytes."""

from hashlib import sha256
from pathlib import Path
import runpy
import subprocess
import sys


def fixtures(source):
    base = source(1)
    i = base.index(b"   procedure Update")
    end = base.index(b"   Value :")
    step = base[i:end].replace(b"Update", b"Step").replace(b"X", b"Sum")
    pair = base[:i] + step + base[i:]
    for total in (None, 4096, 4265):
        yield "one", source(1, total)
        padding = b"" if total is None else source(1, total - len(step))[:-len(base)]
        yield "two", padding + pair
    yield "duplicate", pair.replace(b"Step", b"Update")
    yield "footer", base.replace(b"end Main;", b"end Step;")
    yield "oversize", b" " * (4266 - len(pair)) + pair


def fields(text, procedure, formal):
    header = b"procedure " + procedure + b" (" + formal + b" : in out Small)"
    p = text.index(header) + len(b"procedure ") + 1
    f = p + len(procedure) + 2
    return (f"item {p} {p+len(procedure)} {procedure.decode()} "
            f"{f} {f+len(formal)} {formal.decode()} INPUT_OUTPUT INTEGER_KIND 0 9 0")


def expected(mode, label, text):
    limits = {"normal": "141 585", "procedures": "1 585", "formals": "141 1"}
    yield "limits 4096 4265 " + limits[mode]
    if label == "one":
        yield "accepted 1 1"
        yield fields(text, b"Update", b"X")
    elif label == "two" and mode == "normal":
        yield "accepted 2 2"
        yield fields(text, b"Step", b"Sum")
        yield fields(text, b"Update", b"X")
    else:
        if label == "two":
            first = text.index(b"procedure Update") + len(b"procedure ") + 1
            # Local_Procedures and Accepts, each at two source lower bounds.
            for _ in range(4):
                yield f"guard {mode} 1 1 {first} {first+6} FALSE"
        yield "rejected empty"


def check(binary, family, work, mode):
    source = runpy.run_path(str(family))["source"]
    for label, text in fixtures(source):
        path = work / f"{label}-{len(text)}.adb"
        path.write_bytes(text)
        want = list(expected(mode, label, text))
        result = subprocess.run([binary, path], capture_output=True, text=True)
        got = result.stdout.splitlines()
        print(path.name, sha256(text).hexdigest(), *got, sep=" | ", flush=True)
        if result.returncode or result.stderr or got != want:
            raise RuntimeError((path.name, want, got, result.returncode, result.stderr))


if __name__ == "__main__":
    check(*map(Path, sys.argv[1:4]), sys.argv[4])
