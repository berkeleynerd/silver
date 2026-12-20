"""Compare GNAT reports, x86-64 copy sites, and one-input processes."""

from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import runpy
import subprocess
import sys

REPEAT = 3
PAINT_KIB = 32 * 1024
TYPES = {"Parser_State": 129072, "Metadata": 19208, "Signature": 20, "Formal": 28,
         "Signature_Array": 2820, "Formal_Array": 16380, "Effect_Summary": 4}
BINARY = "bin/read_table"


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def reports(root):
    obj = root / "obj"
    rep = {p.name: p.read_text() for p in obj.glob("*.rep")}
    flags = {"-gnat2022", "-gnata", "-gnato", "-gnatR2s", "-fstack-usage"}
    units = [p for p in obj.glob("*.ali") if not p.name.startswith("b__")]
    assert len(units) == 20
    for unit in units:
        assert flags <= {line[2:] for line in unit.read_text().splitlines() if line.startswith("A ")}
    assert len(rep) == 36
    for name, size in TYPES.items():
        unit = "output_profile.adb" if name == "Parser_State" else "procedure_bindings.ads"
        spec = rep[f"silver_{unit}.rep"]
        assert re.search(rf"^for {name}'(Object_)?Size use {size * 8};$", spec, re.M), name
    rows = []
    for file in sorted(obj.glob("*.su")):
        for line in file.read_text().splitlines():
            entry = line.replace(str(root), "ROOT")
            rows.append((file.name, re.sub(r"<built-in>:([BE])\d+b", r"<built-in>:\1#b", entry)))
    return rep, rows


def code(target, binary):
    names = subprocess.check_output(["nm", binary], text=True)
    data = {}
    for helper in ["normalized", "declaration_at", "procedure_body_at"]:
        symbol, = re.findall(rf"\b(silver_output_profile__{helper}___wrapped_statements\.\d+)$", names, re.M)
        asm = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn",
                                       "--disassemble=" + symbol, binary], text=True)
        (target / f"{helper}.asm").write_text(asm.replace(str(binary), "bin/read_table"))
        lines = [line.split(":", 1)[1].strip() for line in asm.splitlines()
                 if re.match(r"^\s*[0-9a-f]+:\s+", line)]
        fixed = next(int(match[1], 16) for line in lines
                     if (match := re.fullmatch(r"sub\s+\$(0x\w+),%rsp", line)))
        counts = Counter()
        for i, line in enumerate(lines):
            if line.startswith("call") and "<memcpy@plt>" in line:
                # System V x86-64. The emitted sequence sets EDX to n then
                # RSI and RDI to source and destination before the call.
                amount = re.fullmatch(r"mov\s+\$(0x\w+),%edx", lines[i-3])
                if amount and lines[i-2].endswith(",%rsi") and lines[i-1].endswith(",%rdi"):
                    counts[str(int(amount[1], 16))] += 1
                else:
                    counts["other"] += 1
        data[helper] = dict(symbol=symbol, first_sub_rsp=fixed, memcpy_sites=counts,
                            dynamic_sub=any(re.fullmatch(r"sub\s+%\w+,%rsp", x) for x in lines),
                            ss_allocate="<system__secondary_stack__ss_allocate>" in asm)
    return data


def trial(target, root, probes, args, expected):
    def call(command, environment):
        proc = subprocess.run(command + args, cwd=target, env=environment, capture_output=True,
                              text=True, timeout=60)
        if proc.returncode or proc.stdout != expected:
            raise ValueError((command, args, proc.returncode, proc.stdout, proc.stderr))
        return proc.stderr

    env = dict(os.environ)
    env.pop("GNAT_STACK_LIMIT", None)
    rss = call([probes / "rss", root / BINARY], env)
    observer = probes / target.name / BINARY
    output = call([observer], dict(env, GNAT_STACK_LIMIT=str(PAINT_KIB)))
    primary = re.findall(r"ENVIRONMENT TASK\s*\|\s*(\d+)\s*\|\s*(\d+)", output)
    (paint, used), = primary
    assert int(paint) == 1024 * PAINT_KIB and 0 < int(used) < int(paint)
    secondary, = re.findall(r"^SECONDARY (\d+)$", output, re.M)
    (large, metadata), = re.findall(r"^COPIES (\d+) (\d+)$", output, re.M)
    peak = int(re.fullmatch(r"RSS (\d+)\n", rss)[1])
    assert peak > 0
    return (int(used), int(secondary), int(large), int(metadata), peak), output


def fixtures(source):
    yield "idle", b""
    yield "base", source(1)
    for n in (4096, 4097, 4265, 4266):
        yield str(n), source(1, n)
    for n in (4096, 4265):
        yield "footer" + str(n), source(1, n).replace(b"end Main;", b"end Fail;")


def answer(data, guard):
    if not data:
        return ""
    if data.endswith(b"end Fail;\n"):
        return "rejected empty missing\n"
    p, f = data.index(b"Update") + 1, data.index(b"X :") + 1
    first = (f"accepted 1 1 1 1 {p} {p+6} {f} {f+1} INPUT_OUTPUT INTEGER_KIND 0 9 0"
             if len(data) <= guard else "rejected empty")
    return f"{first} original {p} 6 {f} 1\n"


def main(work, control, positions, probes, family):
    assert os.sched_getaffinity(0) == {2}
    assert resource.getrlimit(resource.RLIMIT_STACK)[0] == 65536 * 1024
    original, usage = reports(control)
    changed, other = reports(positions)
    extra = "for Fixture_Max_Length'Size use 32;\nfor Fixture_Max_Length'Alignment use 4;\n\n"
    assert extra in changed["silver_profile.ads.rep"]
    changed["silver_profile.ads.rep"] = changed["silver_profile.ads.rep"].replace(extra, "")
    assert original == changed and usage == other
    result = dict(object_bytes=TYPES, stack_rows=len(usage), paint_kib=PAINT_KIB,
                  objdump=subprocess.check_output(["objdump", "--version"], text=True).splitlines()[0],
                  fixture_sha256={}, frames=[line.rsplit(":", 1)[-1] for _, line in usage
                      if re.search(r":(Declaration_At|Procedure_Body_At|Normalized|Read_Form|Local_Procedures)\t", line)])
    for label, root, guard in [("control", control, 4096), ("positions", positions, 4265)]:
        target = work / label
        target.mkdir()
        samples = {}
        for name, data in fixtures(runpy.run_path(str(family))["source"]):
            path = target / (name + ".adb")
            if data:
                path.write_bytes(data)
                result["fixture_sha256"][name] = digest(path)
            args = [path] if data else []
            rows = []
            for i in range(REPEAT):
                row, output = trial(target, root, probes, args, answer(data, guard))
                (target / f"{name}.{i}.txt").write_text(output)
                rows.append(row)
            if data and path.read_bytes() != data:
                raise ValueError("changed fixture")
            primary, secondary, large, metadata, rss = zip(*rows)
            samples[name] = dict(primary=primary, secondary=secondary, copies_129072=large,
                                 copies_19208=metadata, rss_kib=rss)
        result[label] = dict(exe=digest(root / BINARY), observer=digest(probes / label / BINARY),
                             helpers=code(target, root / BINARY), samples=samples)
    (work / "observed.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Checked {REPEAT * 2 * 2 * len(samples)} independent reader processes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    main(*map(Path, sys.argv[1:]))
