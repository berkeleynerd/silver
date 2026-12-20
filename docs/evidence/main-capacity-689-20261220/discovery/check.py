"""Offline arithmetic for the selected classic GPR readers, with no tool invocation."""
from hashlib import sha256
from pathlib import Path
import runpy
import sys

ALIGN = 4096
LAST = 2**31 - 1


def extent(n):
    return (n // ALIGN + 1) * ALIGN


def first_failure(start, n):
    """Signed operations in order, assuming previous loads succeeded and exact reads."""
    assert 0 <= start <= LAST and start % ALIGN == 0 and n >= 0
    if n > LAST:
        return 473
    end = start + n
    if end > LAST:
        return 478
    final_block = (end // ALIGN) * ALIGN
    assert final_block // ALIGN <= 1 + LAST // ALIGN
    if final_block + ALIGN > LAST:
        return 655
    return None


def table(lines):
    capacity = 500
    while capacity < lines:
        capacity *= 2
    return capacity


def check(packet):
    project = packet.parent / "indexed-main-20261018/programs/argument/program.gpr"
    assert sha256(project.read_bytes()).hexdigest() == (
        "3e99dd2e5c909ebfba6a7d8554d034bcc497b32f275e9a9aad3bd290221725ff")
    assert project.stat().st_size == 541
    family = runpy.run_path(str(packet / "family.py"))
    sizes = [len(family["source"](k)) for k in range(1, 5)]
    assert sizes == [284, 341, 398, 455]
    assert [extent(n) for n in [0, 4095, 4096, 8191, 8192]] == [
        4096, 4096, 8192, 8192, 12288]
    # The configuration interval is an explicit condition, not an observation.
    for paths, start, bound in [(1, 12288, 2147467263), (2, 20480, 2147459071)]:
        for config in (4096, 8191):
            assert extent(541) + paths * extent(config) == start
        assert first_failure(start, bound) is None
        assert start + extent(bound) == LAST - ALIGN + 1
        assert first_failure(start, bound + 1) == 655
        assert first_failure(start, LAST - start) == 655
        assert first_failure(start, LAST - start + 1) == 478
        assert first_failure(start, LAST + 1) == 473
        assert first_failure(start + ALIGN, bound) == 655
        assert table((bound - sizes[0]) // 64 + 2) == 65536000
        print("config paths", paths, "Main start", start, "last length", bound)
    assert 32 * 65536000 <= LAST
    assert 4 * (65536000 + 32768000) == 393216000
    for case, data in family["CASES"].items():
        prefix, _ = data.split(b"procedure Main is", 1)
        spaces, line = prefix.split(b"with Silver_IO;")
        assert line == b"\n"
        p, r = divmod(len(spaces), 64)
        assert spaces == (b" " * 63 + b"\n") * p + b" " * r
        lines = prefix.count(b"\n") + 1
        assert lines == p + 2 and table(lines) == 500
        print(case, "bytes", len(data), "extent", extent(len(data)), "scan lines", lines)
    # One more complete padding line forces the first replacement array.
    for p, expected in [(498, 500), (499, 1000)]:
        data = family["source"](1, sizes[0] + 64 * p)
        assert table(data.split(b"procedure Main is")[0].count(b"\n") + 1) == expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1])
