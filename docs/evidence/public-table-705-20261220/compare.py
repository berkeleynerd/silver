"""Construct the defining positions before invoking either native reader."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FAMILY = HERE.parent / "main-capacity-689-20261220/family.py"
source = runpy.run_path(str(FAMILY))["source"]
WORDS = re.findall(rb"[A-Za-z0-9_]+|:=|\.\.|[^ \t\r\n]", source(1))
assert len(WORDS) == 66 and WORDS[22] == b"Update" and WORDS[24] == b"X"
DECOY = b"-- procedure Update (X : in out Small) is end Step; Sum := X;"
GAPS = (b" ", b"\t", b"\r", b"\n", b"\r\n", DECOY+b"\r", DECOY+b"\n", DECOY+b"\r\n")


def make(proc, formal, gaps):
    # The i-th gap is before zero-based token i, with gap 66 at EOF.
    assert len(gaps) == 67
    out, starts = bytearray(), []
    for i, word in enumerate(WORDS):
        out.extend(gaps[i])
        starts.append(len(out)+1)
        out.extend({b"Update": proc, b"X": formal}.get(word, word))
    out.extend(gaps[-1])
    return bytes(out), (starts[22], len(proc), starts[24], len(formal))


def fixtures():
    for size in (284, 4095, 4096, 4097, 65536):
        yield f"archive/{size}", source(1, size), (size-167, 6, size-159, 1)
    for proc in (b"Update", b"StEp"):
        for formal in (b"X", b"sUm"):
            kind = (proc+b"-"+formal).decode()
            for i in range(67):
                # Move the padding through every gap, including the header
                # and both sides of each name. Other gaps vary independently.
                gaps = [GAPS[(i+3*j) % len(GAPS)] for j in range(67)]
                gaps[i] = DECOY + (b"" if i == 66 else b"\r\n")
                used = len(make(proc, formal, gaps)[0])
                gaps[i] = b" "*(4096-used) + gaps[i]
                data, spans = make(proc, formal, gaps)
                assert len(data) == 4096
                yield f"edge/{kind}/{i}", data, spans
                if i in (0, 22, 23, 24, 25, 49, 58, 66):
                    gaps[i] = b" " + gaps[i]
                    yield f"over/{kind}/{i}", *make(proc, formal, gaps)
            # No gap between any tokens which can touch.
            gaps = [b""] + [b" " if a[-1:].isalnum() and b[:1].isalnum() else b""
                             for a, b in zip(WORDS, WORDS[1:])] + [b""]
            yield f"compact/{kind}", *make(proc, formal, gaps)
    data = source(1)
    assert data[116:122] == b"Update" and data[124:125] == b"X"
    # Stop at every incomplete byte prefix, including after the header,
    # procedure body, Value declaration, Main's call and final name.
    for length in range(len(data) - 1):
        yield f"prefix/{length}", data[:length], None
    for name, old, new in [
        ("formal", b"(X :", b"(Sum :"), ("mode", b"in out", b"inout"),
        ("guard", b"X < 9", b"X <"), ("assignment", b"X + 1", b"X +"),
        ("statement", b"end if;", b"end if"),
        ("wrong close", b"end Update", b"end Step"),
        ("missing declaration end", b"end Update;", b"end Update"),
        ("object", b"Value :", b"Value "), ("wrong call", b"Update (Value)", b"Step (Value)"),
        ("wrong footer", b"end Main;", b"end Update;"),
        ("trailing", b"end Main;", b"end Main; -- end Main;\rMain"),
        ("hidden nonascii", b"end Main;", b"end Main;--\xff")]:
        assert data.count(old) == 1
        bad = data.replace(old, new)
        for size in (len(bad), 4096):
            yield f"broken/{name}/{size}", b" "*(size-len(bad))+bad, None


def expected(src, spans):
    public = "rejected empty"
    isolated = "missing"
    if spans:
        p, n, f, m = spans
        assert src[p-1:p-1+n].lower() in (b"update", b"step")
        assert src[f-1:f-1+m].lower() in (b"x", b"sum")
        isolated = f"original {p} {n} {f} {m}"
        if len(src) <= 4096:
            public = f"accepted 1 1 1 1 {p} {p+n} {f} {f+m} INPUT_OUTPUT INTEGER_KIND 0 9 0"
    return public + " " + isolated


def exercise(binary=None, work=None):
    rows = list(fixtures())
    labels = {name for name, _, _ in rows}
    assert len(labels) == len(rows)
    transcript = []
    for start in range(0, len(rows), 32):
        batch = rows[start:start+32]
        answers = [expected(src, spans) for _, src, spans in batch]
        if binary is not None:
            files = [work / str(i) for i in range(len(batch))]
            for path, (_, src, _) in zip(files, batch, strict=True):
                path.write_bytes(src)
            child = subprocess.run([binary, *files], cwd=work, capture_output=True, timeout=120)
            assert not child.stderr and child.returncode == 0, (batch[0][0], child.stderr)
            answers = child.stdout.decode("ascii").splitlines()
            assert [p.read_bytes() for p in files] == [src for _, src, _ in batch]
        for (name, src, spans), actual in zip(batch, answers, strict=True):
            assert actual == expected(src, spans), (name, actual, expected(src, spans))
            transcript.append([name, len(src), sha256(src).hexdigest(), actual])
    return dict(rows=transcript, groups=Counter(label.split("/")[0] for label in labels),
                admitted=sum(row[-1].startswith("accepted ") for row in transcript),
                distinct=len({row[2] for row in transcript}))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(exercise(*map(Path, sys.argv[1:])), sort_keys=True))
