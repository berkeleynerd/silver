"""Check the isolated matcher against real report bytes and targeted alterations."""
from collections import Counter
import json
import lzma
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRESH = HERE.parent / "project-discovery-693-20261220"
OLD = HERE.parent / "main-capacity-689-20261220"
sys.path.insert(0, str(FRESH))
import check as discovery
from collect import digest
from family import source
from limits import projection
import replay as prior

PACKS = {
    OLD: "432cf1f7741e1c8e17dcde81e53901b9686933d9d0d5f5b4df8134a41f7e363e",
    FRESH: "940f2d87a63b2b3173a122503354f2105f90d7a488bc7b015ff0dc6678ed31f8",
}


def read_pack(folder):
    raw = (folder / "records.json.xz").read_bytes()
    assert digest(raw) == PACKS[folder]
    return prior.parse(lzma.decompress(raw))


def originals():
    old, new = map(read_pack, (OLD, FRESH))
    for case in ("base", "below", "edge", "indexed", "default", "padding"):
        if case in discovery.DIRECT:
            size, indexed = discovery.DIRECT[case]
            row = new["direct"][1][case]
            sites = discovery.direct(row, size, indexed)
            original = row["files"]["main.adb"]
        else:
            indexed = True
            row = old["controls" if case == "base" else "matrix"][1][case]
            original = row["source"]
            sites = prior.verify_source(case, row)
            prior.reports(row, sites)
        key = "main~1.spark" if indexed else "main.spark"
        files = row["files"]
        raw = files[key].encode("ascii")
        src = original.encode("ascii")
        assert src == source(1, len(src))
        assert row["manifest"]["main.adb"] == [len(src), digest(src)]
        assert row["manifest"]["obj/gnatprove/" + key] == [len(raw), digest(raw)]
        assert prior.endpoints(files | {"main~1.spark": files[key]}, sites) == 447
        yield case, src, raw


def locate(src):
    # The exact original generator above fixes this grammar including LF and spaces.
    m, = re.finditer(rb"procedure (Update) \((X) : in out Small\)", src)
    return m.start(1) + 1, len(m[1]), m.start(2) + 1


def field(text):
    # Check that this unique byte occurrence belongs to the intended JSON member
    # by replacing it, then comparing the entire parsed structure.
    doc = prior.parse(text)
    name = doc["entities"][" 1"]["name"]
    token = json.dumps(name).encode("ascii")
    assert text.count(token) == 1 and b"\\" not in token
    doc["entities"][" 1"]["name"] = None
    assert prior.parse(text.replace(token, b"null")) == doc
    return text.index(token) + 1, len(token)


def expected_projection(raw):
    # There is exactly one record with a check tree in each unaltered Main.
    text = raw.decode("ascii")
    m, = re.finditer(r'"check_tree"\s*:\s*', text)
    tree, end = json.JSONDecoder().raw_decode(text, m.end())
    doc = prior.parse(text)
    assert tree == doc["proof"][0]["check_tree"]
    doc["proof"][0]["check_tree"] = {}
    projected = (text[:m.end()] + "{}" + text[end:]).encode()
    assert len(projected) == projection(text) and prior.parse(projected) == doc
    return projected


def folded_model(src, text, owner, tag, first, count, start, width):
    # Unbounded integer arithmetic and concatenation, independent of the loops.
    if not (owner == tag and 1 <= first and 1 <= count <= 4096
            and first + count - 1 <= len(src)
            and 1 <= start and 1 <= width and start + width - 1 <= len(text)):
        return False
    name = src[first-1:first-1+count]
    return text[start-1:start-1+width].lower() == b'"main.' + name.lower() + b'"'


class Probes:
    def __init__(self, binaries, work):
        self.binaries, self.work = binaries, work
        self.calls = Counter()

    def run(self, name, *args, data=b""):
        self.calls[name] += 1
        child = subprocess.run([self.binaries / name, *args], cwd=self.work, input=data,
                               capture_output=True, timeout=15, check=True)
        assert not child.stderr and child.stdout in (b"accepted\n", b"rejected\n")
        return child.stdout == b"accepted\n"

    def match(self, src, text, *args):
        a, b = self.work / "source.bin", self.work / "text.bin"
        a.write_bytes(src)
        b.write_bytes(text)
        result = self.run("run_match", a, b, *map(str, args))
        assert a.read_bytes() == src and b.read_bytes() == text
        assert result == folded_model(src, text, *args)
        return result

    def project(self, raw):
        a, b = self.work / "input.json", self.work / "output.json"
        a.write_bytes(raw)
        b.unlink(missing_ok=True)
        assert self.run("report_projection_probe", a, b)
        assert a.read_bytes() == raw
        return b.read_bytes()

    def policy(self, src, text):
        assert len(src) <= 4096
        return self.run("library_reports_probe", "procedures", src, data=text)


def compare(probes, src, raw, owner):
    first, count, formal = locate(src)
    projected = probes.project(raw)
    assert projected == expected_projection(raw)
    for text in (raw, projected):
        assert probes.match(src, text, owner, owner, first, count, *field(text))
    if len(src) <= 4096:
        assert probes.policy(src, projected)
    return dict(source_bytes=len(src), source_sha256=digest(src), name_first=first,
                formal_first=formal, raw=[len(raw), digest(raw), *field(raw)],
                projected=[len(projected), digest(projected), *field(projected)],
                policy="accepted" if len(src) <= 4096 else "outside current admission")


def span_tests(probes, src, raw):
    first, count, _ = locate(src)
    start, width = field(raw)
    end_name = src.index(b"end Update;") + len(b"end ") + 1
    high = 2**31 - 1
    normal = (3, 3, first, count, start, width)
    tests = {}

    def test(label, expected, args=normal, source_bytes=src, report=raw):
        assert label not in tests
        tests[label] = probes.match(source_bytes, report, *args)
        assert tests[label] == expected, label

    for index, label, wrong in (
            (1, "wrong owner", 4), (1, "zero owner", 0),
            (2, "zero source index", 0), (2, "source overrun", len(src)-count+2),
            (2, "source last integer", high), (2, "shifted name", first+1),
            (3, "empty name", 0), (3, "source count overflow", high),
            (4, "zero field index", 0), (4, "field overrun", len(raw)-width+2),
            (4, "field last integer", high), (4, "shifted field", start+1),
            (5, "empty field", 0), (5, "field count overflow", high),
            (5, "short field", width-1)):
        test(label, False, normal[:index] + (wrong,) + normal[index+1:])
    for label, replacement, expected in (
            ("case", b'"mAIN.uPDATE"', True), ("prefix", b'"Mine.Update"', False),
            ("separator", b'"Main:Update"', False), ("close quote", b'"Main.Update!', False),
            ("open quote", b'!Main.Update"', False), ("spelling", b'"Main.Updata"', False)):
        assert len(replacement) == width
        test(label, expected, report=raw.replace(b'"Main.Update"', replacement))
    # A spelling cannot authenticate a same-spelled use or the surrounding code.
    assert first != end_name
    test("end occurrence", True, (3, 3, end_name, count, start, width))
    changed = src.replace(b"X + 1", b"X + 2")
    assert changed != source(1, len(src)) and locate(changed) == locate(src)
    test("stale source", True, source_bytes=changed)
    test("empty input", False, (3, 3, 1, 1, 1, 8), b"", b"")
    for n in (1, 4096, 4097):
        text = b'"main.' + b'a' * n + b'"'
        test(f"synthetic name length {n}", n <= 4096, (3, 3, 1, n, 1, n+7), b"A"*n, text)
    return tests


def audit_failure(src, raw, first):
    # A fixture-specific inventory, independent of the native spelling test.
    # LF and spaces only. The owner and coordinates come from the generated source.
    doc = prior.parse(raw)
    def coordinates(offset):
        return src.count(b"\n", 0, offset) + 1, offset - src.rfind(b"\n", 0, offset)
    if src != source(1, len(src)):
        return "original"
    if first != locate(src)[0]:
        return "declaration span"
    update = doc["entities"][" 1"]
    if update["name"].lower() != "main.update":
        return "name"
    line, col = coordinates(first-1)
    if update["sloc"] != [dict(file="main.adb", line=line, column=col)]:
        return "declaration location"
    if doc["spark"] != {" 1": "all", " 2": "all"}:
        return "unit coverage"
    if len(doc["proof"]) != 1:
        return "check count"
    row, = doc["proof"]
    if row["entity"] != 1 or row["rule"] != "VC_RANGE_CHECK":
        return "check owner or kind"
    line, col = coordinates(src.index(b"+"))
    for prefix in ("", "check_"):
        if tuple(row[prefix+k] for k in ("file","line","col")) != ("main.adb",line,col):
            return "check location"
    if len(row["check_tree"]) != 2 or any(
            leaf["proof_attempts"]["CVC5"]["result"] != "Valid" for leaf in row["check_tree"]):
        return "raw leaves"
    return None


def altered_reports(probes, src, raw):
    first, count, _ = locate(src)
    assert audit_failure(src, raw, first) is None
    assert audit_failure(src.replace(b"X + 1", b"X + 2"), raw, first) == "original"
    assert audit_failure(src, raw, src.index(b"end Update;")+5) == "declaration span"
    mutations = {}
    for fault in ("name", "declaration line", "primary column", "check column",
                  "owner", "missing row", "missing leaf", "missing coverage"):
        doc = prior.parse(raw)
        entry = doc["entities"][" 1"]
        row, = doc["proof"]
        if fault == "name":
            entry["name"] = "Main.Updata"
        elif fault == "declaration line":
            entry["sloc"][0]["line"] += 1
        elif fault == "primary column":
            row["col"] += 1
        elif fault == "check column":
            row["check_col"] += 1
        elif fault == "owner":
            row["entity"] = 2
        elif fault == "missing row":
            doc["proof"] = []
        elif fault == "missing leaf":
            row["check_tree"].pop()
        else:
            del doc["spark"][" 1"]
        changed = json.dumps(doc).encode()
        projected = probes.project(changed)
        failed_at = audit_failure(src, changed, first)
        assert failed_at == {
            "name": "name", "declaration line": "declaration location",
            "primary column": "check location", "check column": "check location",
            "owner": "check owner or kind", "missing row": "check count",
            "missing leaf": "raw leaves", "missing coverage": "unit coverage",
        }[fault]
        match = probes.match(src, projected, 3, 3, first, count, *field(projected))
        assert match == (fault != "name")
        accepted = probes.policy(src, projected)
        assert accepted == (fault not in {"name", "missing coverage"})
        mutations[fault] = dict(matches=match, policy=accepted, detected_by=failed_at)
    return mutations


def moved_field(probes, src, raw):
    # Synthetic key reordering places the entity *after* the erased tree.
    doc = prior.parse(raw)
    doc["entities"] = doc.pop("entities")
    moved = json.dumps(doc).encode()
    assert prior.parse(moved) == prior.parse(raw)
    projected = probes.project(moved)
    assert projected == expected_projection(moved)
    a, b = field(moved), field(projected)
    assert a[0] > b[0] and a[1] == b[1]
    first, count, _ = locate(src)
    for report, selected in ((moved, a), (projected, b)):
        assert probes.match(src, report, 6, 6, first, count, *selected)
    assert not probes.match(src, projected, 6, 6, first, count, *a)
    return dict(raw=a, projected=b, old_offset_in_projection=False)


def run(binaries, work):
    probes = Probes(binaries, work)
    cases = {name: (src, raw) for name, src, raw in originals()}
    results = {name: compare(probes, *pair, i)
               for i, (name, pair) in enumerate(cases.items(), 1)}
    for src, raw in cases.values():
        assert audit_failure(src, raw, locate(src)[0]) is None
    # The earlier 4,095 and 4,096 originals have equal model and object hashes.
    # Their Update coordinates agree. An actual stale pairing can pass this policy.
    src, raw = cases["below"]
    edge = cases["edge"][0]
    assert edge != src and audit_failure(edge, raw, locate(edge)[0]) is None
    assert probes.policy(edge, probes.project(raw))
    assert results["edge"]["source_sha256"] != digest(src)
    spans = span_tests(probes, *cases["padding"])
    changed = altered_reports(probes, *cases["edge"])
    moved = moved_field(probes, *cases["padding"])
    return dict(originals=results, span_tests=spans, mutations=changed, calls=probes.calls,
                synthetic_moved_field=moved,
                stale_4095_report_with_4096_source=dict(policy=True, same_original=False))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    binaries, work = (Path(s).resolve() for s in sys.argv[1:])
    result = run(binaries, work)
    print(json.dumps(result, indent=2, sort_keys=True))
