"""Compare a linked Linux scalar sample with its reviewed probe, without running it."""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inspect(binary):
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
    return {"code_sha256": hashes, "layout": layout, "libraries": libraries}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", choices=["feeder", "worker"], help="first task declaration")
    parser.add_argument("executable", type=Path)
    args = parser.parse_args()
    ref = json.loads(Path(__file__).with_name("records.json").read_text())["orders"][args.order]
    actual = inspect(args.executable)
    same = actual == ref["linked"]
    print(json.dumps({"matches_linked_selection": same,
                      "executable_sha256": digest(args.executable.read_bytes()), **actual}, indent=2))
    raise SystemExit(0 if same else 1)
