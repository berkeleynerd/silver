"""Each edit makes a separate application. The baseline bytes are never rewritten."""
from pathlib import Path


def sources():
    main = Path(__file__).with_name("main.adb").read_bytes()
    yield "baseline", main
    edits = {
        "comment": (b"procedure Main", b"-- Key pickup\nprocedure Main"),
        "other_player": (b"Result := Claimant;", b"Result := 3 - Claimant;"),
        "always_refuse": (b"Result := Claimant;", b"Result := 0;"),
        "steal": (b"Owner = 0", b"Owner <= 1"),
        "invalid_player": (b"Result := Owner;", b"""Result := Owner;
         if Owner = 0 and then Claimant = 3 then
            Result := 1;
         end if;"""),
    }
    for label, (old, new) in edits.items():
        if main.count(old) != 1:
            raise ValueError(f"ambiguous or missing edit for {label}")
        yield label, main.replace(old, new)
