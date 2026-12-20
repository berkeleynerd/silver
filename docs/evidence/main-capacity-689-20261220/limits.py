"""Replay a conditional bound for the observed Linux configuration templates."""
from pathlib import Path
import json
import lzma
import re

from collect import digest, ROOT
from discovery.check import ALIGN, LAST, extent

HERE = Path(__file__).resolve().parent
# Non-substituted bytes, HOST occurrences, distinct paths of that length.
SHAPES = [(6281, 8, 1), (6445, 9, 1), (6509, 9, 1), (6319, 8, 2)]


def predict(host, temp, digits):
    """Requires exactly these path, PID, selection and lifetime assumptions."""
    assert min(host, temp, digits) > 0
    configs = [[fixed + copies*host + temp + digits]*copies_in_process
               for fixed, copies, copies_in_process in SHAPES]
    starts = [extent(541) + sum(map(extent, paths)) for paths in configs]
    return configs, starts, LAST - ALIGN - max(starts)


def template(text):
    # Erase only the prefix replacements already made by collect.py and PID digits.
    text, n = re.subn(r"\$TEMP/GPR\.\d{7}/", "$TEMP/GPR.$PID/", text)
    assert n == 1 and text.count("$TEMP") == 1 and "$CASE" not in text
    fixed = text.replace("$HOST","").replace("$TEMP","").replace("$PID","")
    return len(fixed.encode()), text.count("$HOST")


def projection(text):
    # The actual reports have no escaped keys or duplicate fields. Preserve the
    # exact bytes outside the observed value spans and compare parsed objects.
    text.encode("ascii")
    raw = json.loads(text)
    decoder = json.JSONDecoder()
    spans, expected = [], []
    for section in ("flow","proof"):
        for item in raw[section]:
            if "check_tree" in item:
                expected.append(item["check_tree"])
                item["check_tree"] = {}
    found = []
    for match in re.finditer(r'"check_tree"\s*:\s*', text):
        value, end = decoder.raw_decode(text, match.end())
        found.append(value)
        spans.append((match.end(),end))
    assert found == expected
    for start,end in reversed(spans):
        text = text[:start]+"{}"+text[end:]
    assert json.loads(text) == raw
    return len(text)


def main():
    runs = json.loads(lzma.decompress((HERE/"records.json.xz").read_bytes()))
    for group,(meta,rows) in runs.items():
        for key, sha in meta["inputs"].items():
            if key.startswith(("$HOST/src/", "$HOST/scripts/")):
                assert digest((ROOT/key[6:]).read_bytes()) == sha, key
        for name,row in rows.items():
            if "files" not in row:
                continue
            files = row["files"]
            sizes = {k:projection(s) for k,s in files.items() if k.endswith(".spark")}
            main_bytes = sizes.pop("main~1.spark")
            assert main_bytes <= 268435456 and max(sizes.values()) <= 262144
            print(group, name, "projected Main", main_bytes, "largest library", max(sizes.values()))
            if "tasks" not in row:
                continue
            configs, starts, limit = predict(row["host_len"], row["temp_len"], 7)
            procs = [p for p in row["trace"]["processes"] if p["name"]=="gprbuild"]
            for (fixed,copies,n), lengths,p in zip(SHAPES, configs, procs, strict=True):
                assert [size for _,size in p["stats"][1:-1]] == lengths
                assert len(p["sample"]) == n
                for sample in p["sample"].values():
                    assert template(sample["text"]) == (fixed,copies)
            print("  lengths",configs,"starts",starts,"last Main length for positions",limit)
    # Independently vary one dimension at a time. These are arithmetic cases.
    assert predict(96,1097,7)[2] == 2147459071
    assert predict(96,1098,7)[2] == predict(96,1097,8)[2] == 2147450879
    assert predict(96,1097,7)[0][-1] == [8191,8191]
    assert predict(97,1097,7)[0][-1] == [8199,8199]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
