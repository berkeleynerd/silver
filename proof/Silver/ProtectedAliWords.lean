module

public import Silver.ProtectedToolReceiptCore
public import Silver.ProtectedToolProject

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali

/-! Normal-return interpretation of Read_Unit. Stable, successful byte I/O
is separate from the checks on the bytes. LF finishes both a word and its
line, so the two buffers below can be flushed separately. Blank lines and
zero-length fields are ignored. No bound is placed on a physical line or
on the number of ignored fields. -/

abbrev Bytes := List Char
abbrev Line := List Bytes

def lf (c : Char) : Bool := c == '\n'
def space (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

def ascii (c : Char) : Bool := decide (0 < c.toNat ∧ c.toNat ≤ 127)

/-- A description of external formatting using arbitrary runs of whitespace,
with or without a final delimiter. In particular, this is not an equation on
the result of the owned lexer. -/
inductive Separated (sep : Char → Bool) : Bytes → List Bytes → Prop
  | empty : Separated sep [] []
  | skip {c cs ws} : sep c = true → Separated sep cs ws → Separated sep (c :: cs) ws
  | last {w} : w ≠ [] → (∀ c ∈ w, sep c = false) → Separated sep w [w]
  | next {w c cs ws} : w ≠ [] → (∀ b ∈ w, sep b = false) → sep c = true →
      Separated sep cs ws → Separated sep (w ++ c :: cs) (w :: ws)

structure Buffer where
  done : List Bytes
  item : Bytes

def Buffer.flush (s : Buffer) : List Bytes :=
  if s.item = [] then s.done else s.done ++ [s.item]

def push (sep : Char → Bool) (s : Buffer) (c : Char) : Buffer :=
  if sep c then ⟨s.flush, []⟩ else ⟨s.done, s.item ++ [c]⟩

def splitFields (sep : Char → Bool) (cs : Bytes) : List Bytes :=
  (cs.foldl (push sep) ⟨[], []⟩).flush

private theorem append_word {sep : Char → Bool} {w : Bytes} (word : ∀ b ∈ w, sep b = false)
    (done : List Bytes) (item : Bytes) :
    w.foldl (push sep) ⟨done, item⟩ = ⟨done, item ++ w⟩ := by
  induction w generalizing item with
  | nil => simp
  | cons c rest ih =>
    rw [List.foldl_cons]
    simp only [push, word c (by simp), Bool.false_eq_true, ↓reduceIte]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (fun b member => word b (by simp [member])) (item ++ [c])

private theorem Separated.flush {sep cs ws} (layout : Separated sep cs ws) (done : List Bytes) :
    (cs.foldl (push sep) ⟨done, []⟩).flush = done ++ ws := by
  induction layout generalizing done with
  | empty => simp [Buffer.flush]
  | skip gap _ ih =>
    rw [List.foldl_cons]
    simpa only [push, gap, ↓reduceIte, Buffer.flush] using ih done
  | last nonempty word =>
    rw [append_word word]
    simp only [Buffer.flush, List.nil_append, nonempty, ↓reduceIte]
  | @next w c cs ws nonempty word gap _ ih =>
    rw [List.foldl_append, append_word word, List.foldl_cons]
    simpa only [List.nil_append, push, gap, ↓reduceIte, Buffer.flush, nonempty,
      List.append_assoc, List.singleton_append] using ih (done ++ [w])

theorem Separated.split {sep cs ws} (layout : Separated sep cs ws) :
    splitFields sep cs = ws := layout.flush []

inductive Lines : List Bytes → List Line → Prop
  | nil : Lines [] []
  | cons {line row rest rows} : Separated space line row → Lines rest rows → Lines (line :: rest) (row :: rows)

def octet (c : Char) : Bool := decide (0 < c.toNat ∧ c.toNat ≤ 255)

def absolute : Bytes → Bool
  | '/' :: _ | '"' :: '/' :: _ => true
  | _ => false

/-- Path bytes after the opening slash of an absolute D dependency are
opaque. All other records, including ignored records, remain ASCII. -/
def supportedBytes (row : Line) : Bool :=
  row.all (fun w => w.all ascii) || match row with
    | ['D'] :: file :: _ => absolute file
    | _ => false

structure Layout (cs : Bytes) (rows : List Line) : Prop where
  standard : ∀ c ∈ cs, octet c = true
  characters : ∀ row ∈ rows, supportedBytes row = true
  fields : ∃ physical, Separated lf cs physical ∧ Lines physical rows

def lex (cs : Bytes) := (splitFields lf cs).map (splitFields space)

theorem Layout.lex {cs rows} (layout : Layout cs rows) : Ali.lex cs = rows := by
  obtain ⟨physical, lines, words⟩ := layout.fields
  rw [Ali.lex, lines.split]
  clear layout lines
  induction words with
  | nil => rfl
  | cons word _ ih => rw [List.map_cons, word.split, ih]

/-- Reset and Append need retain only the stored prefix and Long. Equivalently
for Matches and Number, retain the mathematical word and reject overflow at
its use. Irrelevant fields may be arbitrarily long. -/
def maxWord := maxSourceLength + 16
def unknown := PackageBindings.maxRoutines + 1 + FunctionBindings.maxFunctions +
  ProcedureBindings.maxProcedures + 2 + 4

def digit (c : Char) : Nat := c.toNat - '0'.toNat
def isDigit (c : Char) : Bool := decide ('0' ≤ c ∧ c ≤ '9')
def accumulate (n : Nat) (c : Char) : Nat := n * 10 + digit c

def parseDigits (limit : Nat) (acc : Nat) : Bytes → Option Nat
  | [] => some acc
  | c :: rest =>
    if !isDigit c || decide (digit c > limit) || decide (acc > (limit - digit c) / 10) then none
    else parseDigits limit (accumulate acc c) rest

def number (w : Bytes) : Option Nat :=
  if w.length > maxWord ∨ w = [] ∨ (1 < w.length ∧ w.head? = some '0') then none
  else parseDigits unknown 0 w

/-- Canonical decimal spellings on the producer side specify the value as
a positional numeral, without assuming the native overflow checks pass. -/
structure Numeral (w : Bytes) (n : Nat) : Prop where
  nonempty : w ≠ []
  first : 1 < w.length → w.head? ≠ some '0'
  digits : ∀ c ∈ w, isDigit c = true
  value : w.foldl accumulate 0 = n
  width : w.length ≤ 3

private theorem monotone_digits (w : Bytes) (acc : Nat) :
    acc ≤ w.foldl accumulate acc := by
  induction w generalizing acc with
  | nil => exact Nat.le_refl _
  | cons c rest ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (show acc ≤ accumulate acc c by unfold accumulate; omega) (ih _)

private theorem parseDigits_exact {w : Bytes} {limit acc : Nat}
    (valid : ∀ c ∈ w, isDigit c = true) (small : w.foldl accumulate acc ≤ limit) :
    parseDigits limit acc w = some (w.foldl accumulate acc) := by
  induction w generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    rw [List.foldl_cons] at small ⊢
    have fits := Nat.le_trans (monotone_digits rest (accumulate acc c)) small
    unfold accumulate at fits
    have a : ¬digit c > limit := by omega
    have b : ¬acc > (limit - digit c) / 10 := by omega
    rw [parseDigits]
    simp only [valid c (by simp), Bool.not_true, a, b, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    exact ih (fun d member => valid d (by simp [member])) small

theorem Numeral.number {w n} (rep : Numeral w n) (bound : n ≤ unknown) :
    Ali.number w = some n := by
  have short := Nat.le_trans rep.width (show 3 ≤ maxWord by decide)
  have allowed : ¬(w.length > maxWord ∨ w = [] ∨ (1 < w.length ∧ w.head? = some '0')) := by
    rintro (long | empty | ⟨several, zero⟩)
    · exact Nat.not_lt_of_le short long
    · exact rep.nonempty empty
    · exact rep.first several zero
  rw [Ali.number, ite_eq_right allowed, parseDigits_exact rep.digits (show w.foldl accumulate 0 ≤ unknown from rep.value.symm ▸ bound), rep.value]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
