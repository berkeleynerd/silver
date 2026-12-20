"""Run from the repository root. Inspect existing certificate leaves, without Lean."""

import json
import re
from pathlib import Path


def references():
    note = Path(__file__).with_name("README.md").read_text(encoding="utf-8")
    links = re.findall(r"\]\((?:\.\./){4}([^#)]+)#L(\d+)(?:-L(\d+))?\)", note)
    cited = {}
    for path, first, last in links:
        lines = Path(path).read_bytes().split(b"\n")
        lo, hi = int(first), int(last or first)
        if not 1 <= lo <= hi <= len(lines):
            raise ValueError(f"Invalid range in {path} at {lo} through {hi}")
        cited.setdefault(path, set()).update(range(lo, hi + 1))
    print(f"Checked {len(links)} line ranges")
    return cited


def compare(path, kind, numbers):
    lean = Path("proof/Silver")
    prefix = f"output{kind}Tokens"
    certificate = lean / f"Output{kind}Certificate.lean"
    blocks = re.compile(rf"def {prefix}_block_(\d+)_(\d+) : ReconstructionCertificate :=")
    leaves = {}
    with certificate.open(encoding="utf-8") as stream:
        for line in stream:
            block = blocks.match(line)
            if block:
                start, stop = map(int, block.groups())
                if start + 1 == stop and stop in numbers:
                    leaf = next(stream).strip().split()
                    if leaf[0] != "ReconstructionCertificate.single":
                        raise ValueError(f"Expected a leaf for {path} line {stop}")
                    leaves[stop] = leaf[1]
    wanted = set(leaves.values())
    texts = {}
    files = [certificate] if kind == "Spec" else sorted(lean.glob("OutputBodyLines*.lean"))
    for file in files:
        with file.open(encoding="utf-8") as stream:
            for line in stream:
                if line.startswith(f"def {prefix}_line_"):
                    name = line.split()[1]
                    if name in wanted:
                        literal = next(stream).strip().removeprefix("text := ")
                        texts[name] = json.loads(literal).encode("utf-8")
    source = Path(path).read_bytes().split(b"\n")
    for number in sorted(numbers):
        if source[number - 1] != texts[leaves[number]]:
            raise ValueError(f"Different source text at {path} line {number}")
    print(f"Matched {len(numbers)} cited lines in {path}")


if __name__ == "__main__":
    cited = references()
    for suffix, kind in (("ads", "Spec"), ("adb", "Body")):
        path = f"src/silver_output_profile.{suffix}"
        compare(path, kind, cited[path])
