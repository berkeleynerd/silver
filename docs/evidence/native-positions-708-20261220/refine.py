"""Derive a second, checked-payload variant from the private position trial."""
from pathlib import Path
import sys


def refine(src):
    def substitute(file, changes):
        path = src / ("silver_output_" + file)
        data = path.read_text()
        for old, new, count in changes:
            if data.count(old) != count:
                raise ValueError((path, old))
            data = data.replace(old, new)
        path.write_text(data)

    signature = "function Literal_Length (Text : String; Position : Cursor) return "
    ok = "and then Literal_End (Text, Position'Old + 1) /= 0)"
    substitute("lexical.ads", [
        (signature + "Capacity_Value", signature + "Natural", 2),
        (ok + "\n         and then (if Matched then\n           Position = "
         "Literal_End (Text, Position'Old + 1)\n",
         ok[:-1] + "\n            and then Literal_Length (Text, Position'Old + 1)"
         " <= Capacity_Value'Last)\n         and then (if Matched then\n"
         "           Position = Literal_End (Text, Position'Old + 1)\n", 1),
    ])
    # Check the decoded count only on paths that would append a character.
    for_loop = "Length := Length + 1;"
    substitute("lexical.adb", [
        ("               " + for_loop,
         "               if Length = Capacity_Value'Last then return; end if;\n"
         "               " + for_loop, 1),
        ("\n            " + for_loop,
         "\n            if Length = Capacity_Value'Last then return; end if;\n"
         "            " + for_loop, 1),
    ])
    ok = "              and then Literal_End (Text, Position + 1) /= 0\n"
    substitute("profile.adb", [
        (ok, ok + "              and then Literal_Length (Text, Position + 1)"
         " <= Capacity_Value'Last\n", 1),
    ])


if __name__ == "__main__":
    refine(Path(sys.argv[1]) / "src")
