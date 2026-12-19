"""Compare a linked Linux scalar sample with its reviewed probe, without running it."""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


# Only these complete production images received the relocation review.
# The displacement check below is additional to this exact image match.
PRODUCTION = {
    "feeder": "fa27ec9063f72f54968e1e146efe7a3964d13c39b0d571a13268c7a22ff05338",
    "worker": "c7bec39f1e0294599ce8005cc408313509162fae0f59db79d0b189655458c5b0",
}


def probe_displacements(code, address, listing):
    """Undo the reviewed 32-byte PLT shift in a private copy of .text."""
    restored = bytearray(code)
    counts = {"call": 0, "jmp": 0}
    for line in listing.splitlines():
        match = re.fullmatch(r"\s*([0-9a-f]+):\s+(call|jmp)\s+([0-9a-f]+) <[^>]+@plt>", line)
        if match is None:
            continue
        at, op, target = int(match[1], 16), match[2], int(match[3], 16)
        start = at - address
        if not 0 <= start <= len(code) - 5 or not 0x4530 <= target < 0x4e10:
            raise ValueError("unexpected PLT reference")
        delta = int.from_bytes(code[start + 1:start + 5], "little", signed=True)
        if code[start] != {"call": 0xe8, "jmp": 0xe9}[op] or at + 5 + delta != target:
            raise ValueError("inconsistent direct branch")
        counts[op] += 1
        restored[start + 1:start + 5] = (delta + 32).to_bytes(4, "little", signed=True)
    if counts != {"call": 537, "jmp": 69}:
        raise ValueError(f"unexpected PLT counts: {counts}")
    return digest(restored)


def inspect(binary, *, restore_plt=False):
    def read(*args):
        return subprocess.check_output([*args, str(binary.resolve())], text=True)

    data = binary.read_bytes()
    symbols = {}
    for line in read("nm", "-nS").splitlines():
        fields = line.split()
        if len(fields) == 4:
            address, length, _, name = fields
            symbols[name] = (int(address, 16), int(length, 16))
    section, = [line for line in read("readelf", "-WS").splitlines() if " .text " in line]
    addr, offset, size = (int(field, 16) for field in section.split("PROGBITS")[1].split()[:3])
    code = data[offset:offset + size]
    if len(code) != size:
        raise ValueError("incomplete .text")

    def span(start, end):
        left = symbols[start][0] - addr
        right = sum(symbols[end]) - addr
        if not 0 <= left < right <= len(code):
            raise ValueError(f"bad code span {start} through {end}")
        return digest(code[left:right])

    package = "protected_example__"
    ops = "system__tasking__protected_objects__operations__"
    regions = {
        "gate_and_decode": ("gate__take_B9s", "decode"),
        "feeder": ("feederTKB", "feederTKB"),
        "worker": ("workerTKB", "workerTKB"),
    }
    hashes = {name: span(package + first, package + last)
              for name, (first, last) in regions.items()}
    hashes["dispatch"] = span(ops + "communication_blockIP", ops + "service_entries")
    hashes["full_text"] = digest(code)

    layout = {}
    for name in ["gate", "gateTA", "gateMN", "worker", "feeder", "workerTKB", "feederTKB",
                 "gate__take_B9s", "gate__take_E8s", "gateTF"]:
        at, length = symbols[package + name]
        layout[name] = [hex(at), length]
    layout["secondary_pool"] = symbols["ada_main__sec_default_sized_stacks"][1]
    table = symbols[package + "gateTA"][0]
    relocations = {}
    for line in read("readelf", "-rW").splitlines():
        fields = line.split()
        if len(fields) == 4 and fields[2] == "R_X86_64_RELATIVE":
            relocations[int(fields[0], 16)] = int(fields[3], 16)
    for offset, role in [(0, "gate__take_B9s"), (8, "gate__take_E8s")]:
        if relocations.get(table + offset) != symbols[package + role][0]:
            raise ValueError(f"unexpected callback for {role}")
    libraries = re.findall(r"\(NEEDED\).*?\[(.*?)\]", read("readelf", "-dW"))
    result = {"code_sha256": hashes, "layout": layout, "libraries": libraries}
    if restore_plt:
        listing = read("objdump", "--no-show-raw-insn", "-d", "-j", ".text")
        result["text_with_probe_displacements_sha256"] = probe_displacements(code, addr, listing)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", choices=["feeder", "worker"], help="first task declaration")
    parser.add_argument("executable", type=Path)
    args = parser.parse_args()
    ref = json.loads(Path(__file__).with_name("records.json").read_text())["orders"][args.order]
    executable_hash = digest(args.executable.read_bytes())
    production = executable_hash == PRODUCTION[args.order]
    probe = executable_hash == ref["native_sha256"]["out/bin/native/main"]
    actual = inspect(args.executable, restore_plt=production)
    compared = actual.copy()
    if production:
        compared["code_sha256"] = dict(actual["code_sha256"],
                                       full_text=compared.pop("text_with_probe_displacements_sha256"))
    same = (probe or production) and compared == ref["linked"]
    print(json.dumps({"matches_linked_selection": same,
                      "reviewed_image": "production" if production else "probe" if probe else None,
                      "executable_sha256": executable_hash, **actual}, indent=2))
    raise SystemExit(0 if same else 1)
