module

public import Silver.NamesEquations

@[expose] public section

namespace Silver.LocalInput.Scanner

def withFirst (text : Source) : Nat := Cursor.triviaPosition text 1
def withAfter (text : Source) : Nat := Named.identifierEnd text (withFirst text)
def ioFirst (text : Source) : Nat := Cursor.triviaPosition text (withAfter text)
def ioAfter (text : Source) : Nat := Named.identifierEnd text (ioFirst text)
def dot (text : Source) : Nat := Cursor.triviaPosition text (ioAfter text)

/-- Dispatch uses only the two complete identifiers and the next nontrivia
byte. Offsets are one-based and the identifier ends are exclusive. -/
structure Prefix (text : Source) : Prop where
  valid : Names.ValidText text
  allowed : text.all allowedCharacter = true
  withOK : withAfter text ≠ 0
  withWord : Named.nameIs text (withFirst text) (withAfter text)
    ("with".toList.map Char.toNat) = true
  ioOK : ioAfter text ≠ 0
  ioWord : Named.nameIs text (ioFirst text) (ioAfter text)
    ("silver_io".toList.map Char.toNat) = true
  dotBound : dot text ≤ text.length
  dotByte : Cursor.byteAt text (dot text) = 46

end Silver.LocalInput.Scanner
