"""Read-only Linux checks on #689's pinned GNATprove and discovery observations."""
from collections import Counter
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import struct
import subprocess
import sys

GPR2 = "96e4283834e3c56d51f986c059770be48efaf22a"
GNATPROVE = "544e6da2eedc24ce87d9200d44f61e8e789726466e81e68bf8935489d7f5323e"


def digest(data):
    return sha256(data).hexdigest()


def embedded(binary, db):
    """Verify the operands in this specific x86-64 elaborator."""
    data = binary.read_bytes()
    assert len(data) == 70178624 and digest(data) == GNATPROVE
    sections = subprocess.check_output(["readelf", "-SW", binary], text=True)
    m = re.search(r"\.rodata\s+PROGBITS\s+(\w+)\s+(\w+)\s+(\w+)", sections)
    base, offset, size = [int(s, 16) for s in m.groups()]

    def string_at(addr, bounds):
        assert base <= bounds and bounds + 8 <= base + size
        first, last = struct.unpack_from("<ii", data, offset + bounds - base)
        assert first == 1 and last >= first and base <= addr and addr + last <= base + size
        return data[offset + addr - base:offset + addr - base + last]

    function = "gpr2__kb__embedded___elabb"
    asm = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn",
                                   "--disassemble=" + function, binary], text=True)
    assert f"<{function}>:" in asm
    code = [s.strip() for s in re.findall(r"^\s*[a-f0-9]+:\s+(.+)$", asm, re.M)]
    assert len(code) == 71*6 + 2
    assert re.fullmatch(r"sub\s+\$0x8,%rsp", code.pop(0))
    assert re.fullmatch(r"add\s+\$0x8,%rsp", code.pop(-6))
    pairs = {}
    for i in range(71):
        regs = {}
        for op in code[6*i:6*i+5]:
            m = re.fullmatch(r"lea\s+0x[0-9a-f]+\(%rip\),%(\w+)\s+# ([0-9a-f]+) <.+>", op)
            assert m, op
            regs[m[1]] = int(m[2], 16)
        assert regs["rdi"] == 0x1499d60 and "<gpr2__kb__embedded__knowledge_base>" in code[6*i+4]
        transfer = "call" if i < 70 else "jmp"
        assert code[6*i+5].split() == [transfer, "66a540", "<gpr2__containers__name_value_map_package__include>"]
        name = string_at(regs["rsi"], regs["rdx"]).decode("ascii")
        assert name not in pairs
        pairs[name] = string_at(regs["rcx"], regs["r8"])

    expected = {}
    for pattern in ("*.xsd", "*.ent", "*.xml"):
        for path in sorted(db.glob(pattern)):
            raw = path.read_bytes()
            assert b"\r" not in raw
            expected[path.name] = raw.rstrip(b"\n").replace(b"\t", b"    ")
    assert list(pairs.items()) == list(expected.items())
    assert Counter(Path(n).suffix for n in pairs) == {".xsd": 1, ".ent": 7, ".xml": 63}
    assert sum(map(len, pairs)) == 1102 and sum(map(len, pairs.values())) == 258504
    tags = Counter(t for v in pairs.values() for t in re.findall(rb"<getenv[^>]*>", v))
    assert tags == {b'<getenv name="PIKEOS_VERSION" />': 3, b'<getenv name="WIND_BASE">': 3}
    assert b'<executable prefix="1">' in pairs["compilers.xml"]
    print("gnatprove", digest(data))
    print("ordered map rows (key, bytes, SHA-256 of value)")
    for k, v in pairs.items():
        print(k, len(v), digest(v))
    print("71 distinct keys, 1102 key bytes, 258504 value bytes")
    print("getenv start tags", sorted(tags.items()))


def sources(root):
    evidence = root / "docs/evidence"
    archive = evidence / "cr-comment-gpr2-20261018" / f"gpr-{GPR2}.tar.gz"
    assert digest(archive.read_bytes()) == "7fd2540c0303082490c74963f9b6752a092fdc61421cf53654a0ad785e9de4e5"
    project = (evidence / "indexed-main-20261018/programs/argument/program.gpr").read_bytes()
    assert digest(project) == "3e99dd2e5c909ebfba6a7d8554d034bcc497b32f275e9a9aad3bd290221725ff"
    listed = re.search(rb"for Source_Files use \((.+)\);", project)[1]
    main, *libs = re.findall(r'"(\w+\.ad[bs])"', listed.decode("ascii"))
    assert main == "main.adb" and len(set(libs)) == len(libs) == 6
    fixed = {name: (root / "src" / name).read_bytes() for name in libs}
    assert all(b.isascii() and b"\r" not in b for b in fixed.values())
    assert sum(map(len, fixed.values())) == 10590 and max(map(len, fixed.values())) == 3358
    fixed["program.gpr"] = project
    rows = json.loads(lzma.decompress((evidence / "main-capacity-689-20261220/records.json.xz").read_bytes()))
    checked = 0
    for settings, cases in rows.values():
        assert settings["tools"]["gnatprove"] == GNATPROVE
        for row in cases.values():
            if not row.get("trace"):
                continue
            parent, = [p for p in row["trace"]["processes"] if p["name"] == "gnatprove"]
            assert [n for n in parent["reads"] if n.endswith((".adb", ".ads", ".gpr"))] == [
                "$CASE/" + n for n in ["program.gpr", *sorted(libs)]]
            manifest = row["manifest"]
            assert {p for p in manifest if "/" not in p} == {main, *fixed}
            for name, data in fixed.items():
                assert manifest[name] == [len(data), digest(data)]
            assert row["case_len"] == 132
            lengths = [row["case_len"] + 1 + len(f) for f in [main, *fixed]]
            assert sum(lengths) == 1189 and max(lengths) == 155
            checked += 1
    assert checked == 8
    print("GPR2 source archive", digest(archive.read_bytes()))
    print("8 traced projects, 1189 full pathname bytes per set, longest 155")
    print("6 ASCII companions, 10590 source bytes, longest 3358")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    repo = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).resolve().parents[4]
    image = Path(sys.argv[1])
    embedded(image / "bin/gnatprove", image / "libexec/spark/share/gprconfig")
    sources(repo)
