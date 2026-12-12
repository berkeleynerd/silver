module

public import Silver.ProtectedWhyInput

@[expose] public section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why

/-- Quoted bytes of a producer lexeme. The outer JSON grammar validates
escapes. They remain distinguishable from an unescaped control tag. -/
inductive Quoted : Word → List Nat → Word → Prop
  | done (w) : Quoted w [] w
  | plain {w c rest last} : c ≠ 34 → c ≠ 92 → Quoted (w.append c) rest last → Quoted w (c :: rest) last
  | escape {w c rest last} : Quoted {w with long := true} rest last → Quoted w (92 :: c :: rest) last

theorem Quoted.scan {w bytes last} (quoted : Quoted w bytes last) (rest : List Nat) :
    tokenize (.quoted w false) (bytes ++ 34 :: rest) =
      ((tokenize .between rest).1, .quoted last :: (tokenize .between rest).2) := by
  induction quoted with
  | done => simp [tokenize, lexByte]
  | plain ordinary backslash _ ih =>
    simp only [List.cons_append, tokenize, lexByte, backslash, ordinary, ↓reduceIte, List.nil_append]
    exact ih
  | escape _ ih =>
    simp only [List.cons_append, tokenize, lexByte, ↓reduceIte, List.nil_append]
    exact ih

inductive Digits : Word → List Nat → Word → Prop
  | done (w) : Digits w [] w
  | more {w c rest last} : digit c = true → Digits (w.append c) rest last → Digits w (c :: rest) last

theorem Digits.scan {w bytes last} (digits : Digits w bytes last) (c : Nat)
    (stop : digit c = false) (rest : List Nat) :
    tokenize (.digits w) (bytes ++ c :: rest) =
      ((tokenize .between (c :: rest)).1, .number last :: (tokenize .between (c :: rest)).2) := by
  induction digits with
  | done => simp [tokenize, lexByte, stop]
  | more isDigit _ ih =>
    rw [List.cons_append, tokenize]
    simp only [lexByte, isDigit, ↓reduceIte, List.nil_append]
    exact ih

/-- Byte spelling of structural events on the same complete document.
Every decimal token has a delimiter, since the root is an object. -/
inductive Spelling : List Nat → List Token → Prop
  | empty : Spelling [] []
  | gapByte {c rest ts} : digit c = false → c ≠ 34 → gap c = true →
      Spelling rest ts → Spelling (c :: rest) ts
  | separator {c rest ts} : digit c = false → c ≠ 34 → gap c = false →
      Spelling rest ts → Spelling (c :: rest) (.punctuation c :: ts)
  | string {bytes w rest ts} : Quoted {} bytes w → Spelling rest ts →
      Spelling (34 :: (bytes ++ 34 :: rest)) (.quoted w :: ts)
  | number {c bytes w endByte rest ts} : digit c = true → Digits (Word.append {} c) bytes w →
      digit endByte = false → Spelling (endByte :: rest) ts →
      Spelling (c :: (bytes ++ endByte :: rest)) (.number w :: ts)

theorem Spelling.lexed {bytes ts} (format : Spelling bytes ts) :
    tokenize .between bytes = (.between, ts) := by
  induction format with
  | empty => rfl
  | gapByte no quote space _ ih =>
    simp only [tokenize, lexByte, no, Bool.false_eq_true, ↓reduceIte, delimiter, quote, space, ih, List.nil_append]
  | separator no quote ordinary _ ih =>
    simp only [tokenize, lexByte, no, Bool.false_eq_true, ↓reduceIte, delimiter, quote, ordinary, ih,
      List.singleton_append]
  | string text _ ih =>
    rw [tokenize]
    simp only [lexByte, show digit 34 = false by decide, Bool.false_eq_true, ↓reduceIte, delimiter,
      text.scan, ih, List.nil_append]
  | number isDigit digits stop _ ih =>
    rw [tokenize]
    simp only [lexByte, isDigit, ↓reduceIte, digits.scan _ stop, ih, List.nil_append]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
