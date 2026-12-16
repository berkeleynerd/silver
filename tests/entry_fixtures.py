"""Replay the byte-identical indexed #570 Linux entry inputs and evidence."""

import gzip
import hashlib
import json
from pathlib import Path

PACKET = Path(__file__).resolve().parents[1] / "docs/evidence/protected-entries-570-20261216"
RECORDS = json.loads((PACKET / "records.json").read_text())
AUTHOR = ("main.adb", "protected_example.ads", "protected_example.adb")


def blob(digest: str) -> bytes:
    data = gzip.decompress((PACKET / "blobs" / (digest + ".gz")).read_bytes())
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"corrupt entry fixture {digest}")
    return data


def original(case: str, directory: Path) -> tuple[Path, Path, Path]:
    directory.mkdir(exist_ok=True)
    for name in AUTHOR:
        (directory / name).write_bytes(blob(RECORDS[case]["inputs"][name]))
    return tuple(directory / name for name in AUTHOR)


def reports(case: str, directory: Path) -> None:
    for name, digest in RECORDS[case]["reports"].items():
        path = directory / name
        if directory.resolve() not in path.resolve().parents:
            raise ValueError(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(blob(digest))
