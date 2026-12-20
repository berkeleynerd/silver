"""Independent recognizer for these fixtures, not for general Ada or Silver.

Read physical sources first, without trusting generator labels or solver output.
Exact lines constrain the small grammar so no unmatched code is ignored.
"""
import re


def inventory(root, guarded=True):
    spec, body, main = (iter(enumerate((root / name).read_text("ascii").splitlines(), 1))
                        for name in ("p.ads", "p.adb", "main.adb"))
    records = []

    def literal(stream, line):
        number, text = next(stream)
        assert text == line, (number, text, line)
        return number

    def mark(file, line, rule, name):
        records.append([file, line, rule, name])

    literal(spec, "package P is")
    literal(spec, "   pragma SPARK_Mode (On);")
    literal(spec, "   subtype Small is Integer range 0 .. 9;")
    literal(body, "package body P is")
    literal(body, "   pragma SPARK_Mode (On);")
    objects, functions, procedures = set(), set(), set()
    number, text = next(body)
    while match := re.fullmatch(r"   (S[0-9]+) : Small := ([0-9]);", text):
        name = match[1]
        assert name not in objects
        objects.add(name)
        mark("p.adb", number, "literal_fits", name)
        number, text = next(body)

    for decl_line, decl in spec:
        if decl == "end P;":
            break
        prefix = decl.removesuffix(";") + " is"
        if match := re.fullmatch(r"   function (F\d+) \(Y : in Small\) return Small;", decl):
            name = match[1]
            assert name not in functions and not procedures
            mark("p.ads", decl_line, "termination", name)
            if text == prefix:
                literal(body, "   begin")
                value_line, returned = next(body)
                value = re.fullmatch(r"      return (Y|F\d+ \(Y\));", returned)[1]
                literal(body, f"   end {name};")
            else:
                value_line = number
                assert text.startswith(prefix)
                value = re.fullmatch(r" \((Y|F\d+ \(Y\))\);", text[len(prefix):])[1]
            if value != "Y":
                callee = value.split()[0]
                assert callee in functions
                mark("p.adb", value_line, "small_actual", callee)
            mark("p.adb", value_line, "small_return", name)
            functions.add(name)
        else:
            name = re.fullmatch(r"   procedure (Update|U\d+) \(X : in out Small\);", decl)[1]
            assert name not in procedures and "Update" not in procedures
            assert text == prefix
            literal(body, "   begin")
            # X and every initialized state object enter with their full Small range.
            # Every transfer below preserves that invariant, including the identity
            # branch at joins. Record even sites requiring no dynamic conversion.
            while True:
                row, statement = next(body)
                if called := re.fullmatch(r"      X := (F\d+) \(X\);", statement):
                    assert called[1] in functions
                    mark("p.adb", row, "small_actual", called[1])
                    mark("p.adb", row, "small_copy", "X")
                elif re.fullmatch(r"      if X = [0-9] then", statement):
                    line, assignment = next(body)
                    assert re.fullmatch(r"         X := [0-9];", assignment)
                    mark("p.adb", line, "literal_fits", "X")
                    literal(body, "      end if;")
                elif test := re.fullmatch(r"      if X < (S\d+) then", statement):
                    cell = test[1]
                    assert cell in objects
                    line = literal(body, f"         X := {cell};")
                    mark("p.adb", line, "small_copy", "X")
                    literal(body, "      end if;")
                    line = literal(body, f"      {cell} := X;")
                    mark("p.adb", line, "small_copy", cell)
                else:
                    if guarded:
                        assert statement == "      if X < 9 then"
                        row = literal(body, "         X := (X + 1);")
                        literal(body, "      end if;")
                    else:
                        assert statement == "         X := (X + 1);"
                    # Even without the guard, [0,9]+1 lies within Integer.
                    mark("p.adb", row, "integer_addition", name)
                    mark("p.adb", row, "range" if guarded else "unsafe_range", name)
                    literal(body, f"   end {name};")
                    break
            procedures.add(name)
        number, text = next(body)
    assert decl == "end P;" and text == "end P;" and "Update" in procedures
    literal(main, "with P;")
    literal(main, "procedure Main is")
    literal(main, "   pragma SPARK_Mode (On);")
    initial = literal(main, "   X : P.Small := 1;")
    mark("main.adb", initial, "literal_fits", "X")
    literal(main, "begin")
    call = literal(main, "   P.Update (X);")
    mark("main.adb", call, "small_in_out", "Update")
    literal(main, "end Main;")
    assert not any(list(stream) for stream in (spec, body, main))
    return records
