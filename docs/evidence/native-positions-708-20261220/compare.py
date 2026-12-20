"""Compare the exact same original with the unchanged and private readers."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE.parent / "public-table-705-20261220/compare.py"))
source, make, words = (base[key] for key in ("source", "make", "WORDS"))
LIMITS = [4096, 4265, 4265]


def fixtures():
    yield from base["fixtures"]()
    # Hold every nontrivia byte fixed. Include the one-byte overshoot.
    for size in range(4098, 4267):
        yield f"sweep/{size}", source(1, size), (size-167, 6, size-159, 1)
    for proc in (b"Update", b"StEp"):
        for formal in (b"X", b"sUm"):
            name = (proc + b"-" + formal).decode()
            # Compact tail keeps all four fields reachable before the guard.
            gaps = [b""] + [b" " if a[-1:].isalnum() and b[:1].isalnum() else b""
                             for a, b in zip(words, words[1:])] + [b""]
            gaps[0] = base["DECOY"] + b"\r\n"
            _, (p, n, f, m) = make(proc, formal, gaps)
            for field, pos in enumerate((p, p+n, f, f+m)):
                for cursor in (4096, 4097, 4098):
                    case = gaps.copy()
                    case[0] += b" " * (cursor-pos)
                    data, spans = make(proc, formal, case)
                    assert len(data) <= 4265
                    yield f"fields/{name}/{field}/{cursor}", data, spans
            for size in (4095, 4096, 4097, 4265, 4266):
                for i in (0, 22, 23, 24, 25, 66):
                    case = gaps.copy()
                    data, _ = make(proc, formal, case)
                    # Only the comment grows. Include fake declarations and
                    # terminators before and after both real defining slots.
                    comment = b"-- " + proc + b" (" + formal + b" : in out Small) is end Main;"
                    case[i] += comment + b"-" * (size-len(data)-len(comment)-1) + b"\n"
                    data, spans = make(proc, formal, case)
                    assert len(data) == size
                    yield f"comments/{name}/{size}/{i}", data, spans
    for name, old, new in [
        ("close", b"end Update;", b"end UpdatX;"),
        ("object", b"Value :", b"Value  "),
        ("call", b"Update (Value)", b"Update (Other)"),
        ("footer", b"end Main;", b"end Maix;"),
        ("suffix", b"end Main;", b"end Main; -- end Main;\rMain"),
        ("alphabet", b"end Main;", b"end Main;--\xff"),
    ]:
        data = source(1).replace(old, new)
        for size in (4097, 4256, 4265, 4266):
            yield f"late/{name}/{size}", b" "*(size-len(data))+data, None


def expect(src, spans, limit):
    if not spans:
        return "rejected empty missing"
    p, n, f, m = spans
    assert src[p-1:p-1+n] in (b"Update", b"StEp")
    assert src[f-1:f-1+m] in (b"X", b"sUm")
    result = "rejected empty"
    if len(src) <= limit:
        result = f"accepted 1 1 1 1 {p} {p+n} {f} {f+m} INPUT_OUTPUT INTEGER_KIND 0 9 0"
    return result + f" original {p} {n} {f} {m}"


def exercise(work=None, *bins):
    rows = list(fixtures())
    assert len(set(name for name, _, _ in rows)) == len(rows)
    transcript = []
    if work:
        assert len(bins) == len(LIMITS)
    for start in range(0, len(rows), 32):
        batch = rows[start:start+32]
        columns = []
        if work:
            paths = [work / f"{i}.adb" for i in range(len(batch))]
            for path, (_, data, _) in zip(paths, batch, strict=True):
                path.write_bytes(data)
        for j, limit in enumerate(LIMITS):
            answers = [expect(src, spans, limit) for _, src, spans in batch]
            if work:
                child = subprocess.run([bins[j], *paths], cwd=work, capture_output=True, timeout=120)
                assert not child.stderr and child.returncode == 0, (j, start, child.stderr)
                assert [p.read_bytes() for p in paths] == [data for _, data, _ in batch]
                seen = child.stdout.decode("ascii").splitlines()
                for (name, _, _), actual, expected in zip(batch, seen, answers, strict=True):
                    assert actual == expected, (name, actual, expected)
                answers = seen
            columns.append(answers)
        for (name, src, _), *results in zip(batch, *columns, strict=True):
            transcript.append([name, len(src), sha256(src).hexdigest(), *results])
    return dict(rows=transcript, distinct=len({row[2] for row in transcript}),
                groups=Counter(row[0].split("/")[0] for row in transcript),
                accepted=[sum(r[i+3].startswith("accepted ") for r in transcript)
                          for i in range(len(LIMITS))])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(exercise(*map(Path, sys.argv[1:])), sort_keys=True))
