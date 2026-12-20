"""Feed exact archival pairs and independently constructed challenge cases to Ada."""
from pathlib import Path
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MATCH = HERE.parent / "report-match-699-20261220"
sys.path.insert(0, str(MATCH))
import exercise as earlier


def build_case(routine=b"Update", formal=b"X", gap=b" ", before=b"", after=b""):
    # Record the defining offsets while constructing a fixture. Neither
    # offset is an argument to the reader or its composed report check.
    head = b"with Silver_IO ; procedure Main is pragma SPARK_Mode ( On ) ;"
    header = b"subtype Small is Integer range 0 .. 9 ; procedure"
    body = b": in out Small ) is begin if @ < 9 then @ := ( @ + 1 ) ; end if ; end"
    tail = b"; Value : Small := 1 ; begin # ( Value ) ; end Main ;"
    prefix = before + gap.join(head.split() + header.split()) + gap
    opening = prefix + routine + gap + b"(" + gap
    rest = body.replace(b"@", formal).split() + [routine] + tail.replace(b"#", routine).split()
    src = opening + formal + gap + gap.join(rest) + after
    return src, [len(prefix)+1, len(routine), len(opening)+1, len(formal)]


class Trials:
    def __init__(self, native=None):
        self.native = native
        self.cases = {}

    def check(self, label, source, spans, *, snapshot=None, text=b'"Main.Update"',
              field=None, match=True, production=None):
        assert label not in self.cases
        if snapshot is None:
            snapshot = source
        if field is None:
            field = (1, len(text))
        if production is None:
            production = spans
        admission = ("outside" if len(source) > 4096 else
                     "accepted" if production else "rejected")
        expected = ["missing", admission, str(match).upper()]
        if spans:
            expected[0] = "MAIN 1 1 1 INPUT_OUTPUT " + " ".join(map(str, spans))
        if admission == "accepted":
            first, width, param, count = production
            expected[1] = (f"1 1 1 INPUT_OUTPUT {first} {first+width} "
                           f"{param} {param+count} INTEGER_KIND 0 9 0")
        # Independently check the composed result against the expected
        # definition, whole-byte equality and the unbounded spelling oracle.
        tag = len(self.cases) + 1
        assert match == bool(snapshot == source and spans and earlier.folded_model(
            source, text, tag, tag, *spans[:2], *field)), label
        if self.native:
            self.native.calls["run_reader"] += 1
            paths = [self.native.work / f for f in ("original", "current", "report")]
            contents = [snapshot, source, text]
            for path, data in zip(paths, contents, strict=True):
                path.write_bytes(data)
            obs = subprocess.run([self.native.binaries / "run_reader", *paths,
                                  str(tag), *map(str, field)], cwd=self.native.work,
                                 capture_output=True, timeout=15)
            assert obs.returncode == 0 and not obs.stderr, (label, obs)
            assert [p.read_bytes() for p in paths] == contents
            lines = [s.strip() for s in obs.stdout.decode("ascii").splitlines()]
            assert lines == expected, (label, lines, expected)
        self.cases[label] = dict(size=len(source), definition=spans, production=admission,
                                 identical=snapshot == source, bound_match=match)


def run(probes=None):
    trial = Trials(probes)
    baseline = earlier.prior.parse((MATCH / "results.json").read_bytes())["originals"]
    archived = {}
    for case, src, raw in earlier.originals():
        row = baseline[case]
        assert [len(src), earlier.digest(src)] == [row["source_bytes"], row["source_sha256"]]
        spans = [row["name_first"], 6, row["formal_first"], 1]
        assert src[spans[0]-1:spans[0]+5] == b"Update" and src[spans[2]-1:spans[2]] == b"X"
        projected = earlier.expected_projection(raw)
        if probes:
            assert probes.project(raw) == projected
            if len(src) <= 4096:
                assert probes.policy(src, projected)
        for kind, data in [("raw", raw), ("projected", projected)]:
            field = earlier.field(data)
            assert [len(data), earlier.digest(data), *field] == row[kind]
            trial.check(case+" "+kind, src, spans, text=data, field=field)
        archived[case] = src, spans, raw
    assert len(archived) == 6 and len({src for src, _, _ in archived.values()}) == 5

    src, spans, raw = archived["edge"]
    field = earlier.field(raw)
    trial.check("shifted field", src, spans, text=raw, field=(field[0]+1, field[1]), match=False)
    trial.check("other procedure", src, spans, text=b'"Main.Step"', match=False)
    trial.check("shared ALI", src, spans, snapshot=archived["below"][0],
                text=archived["below"][2], field=earlier.field(archived["below"][2]), match=False)
    trial.check("stale padding", b"\t"+src[1:], spans, snapshot=src, text=raw, field=field, match=False)
    trial.check("stale case", src.replace(b"Update", b"UPDATE", 1), spans,
                snapshot=src, text=raw, field=field, match=False)
    trial.check("rebound stale report", src, spans, text=archived["below"][2],
                field=earlier.field(archived["below"][2]))

    comment = b"-- procedure Update (X : in out Small) is\r\n"
    decoy, offsets = build_case(before=comment, after=b"-- end Update")
    trial.check("decoys", decoy, offsets)
    repeated = {}
    for name, marker in [("comment", b"procedure "), ("end", b"end "), ("call", b"begin ")]:
        p = decoy.index(marker + b"Update") + len(marker) + 1
        assert p != offsets[0]
        args = decoy, b'"Main.Update"', 1, 1, p, 6, 1, 13
        assert earlier.folded_model(*args)
        if probes:
            assert probes.match(*args)
        repeated[name] = p

    for label, gap in [("tabs", b"\t"), ("CR", b"--X\r"), ("LF", b"--\n"),
                       ("CRLF", b"--Update X\r\n"), ("long gaps", b"--"+b"X"*1024+b"\r")]:
        trial.check(label, *build_case(gap=gap, after=b"--no newline"))
    trial.check("mixed case", *build_case(b"uPDaTE", b"x"))
    trial.check("step x", *build_case(b"Step"), text=b'"Main.Step"')
    trial.check("step sum", *build_case(b"Step", b"Sum"), text=b'"Main.Step"')
    original, _ = build_case()
    changed, changed_spans = build_case(formal=b"Sum")
    trial.check("stale formal", changed, changed_spans, snapshot=original, match=False)
    trial.check("renamed formal", changed, changed_spans)
    other, other_spans = build_case(formal=b"Y")
    trial.check("outside templates", other, None, production=other_spans, match=False)

    base, _, _ = archived["base"]
    for label, old, new in [
        ("no definition", b"procedure Update", b"procedure "),
        ("missing colon", b"(X :", b"(X "),
        ("inconsistent formal", b"(X :", b"(Sum :"),
        ("wrong mode", b"in out", b"inout"),
        ("closing mismatch", b"end Update", b"end Step"),
        ("call mismatch", b"Update (Value)", b"Step (Value)"),
        ("identifier tail", b"Update (X", b"Update_X (X"),
        ("number boundary", b"9 then", b"9then"),
        ("split assignment", b"X :=", b"X : ="),
        ("split range", b"0 ..", b"0 . ."),
        ("comment consumes name", b"procedure Update", b"procedure --Update"),
    ]:
        assert base.count(old) == 1
        trial.check(label, base.replace(old, new), None, match=False)
    for label, damaged in [
        ("empty", b""), ("only trivia", comment), ("short", base[:-2]),
        ("final hyphen", base+b"-"), ("extra token", base+b"Update"),
        ("NUL in comment", base+b"--\0"), ("non-ASCII", b"--\xff\n"+base),
        ("overlong bad suffix", archived["padding"][0]+b"--\x7f"),
    ]:
        trial.check(label, damaged, None, match=False)
    return dict(cases=trial.cases, decoys_matching_spelling_only=repeated)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    native = earlier.Probes(*map(Path, sys.argv[1:]))
    data = run(native)
    print(json.dumps(data | {"calls": native.calls}, sort_keys=True, indent=2))
