module

public import Silver.LocalInputSourcePrefix
public import Silver.LocalInputProgram
public import Silver.GuardedDecimal

@[expose] public section

namespace Silver.LocalInput.Scanner

set_option maxHeartbeats 350000
set_option maxRecDepth 8000

/-- The same spelling table is consumed by Take, Is_Word and the Ada
renderer. Words use the entire identifier. Punctuation is a byte slice. -/
inductive Token
  | withK | silverIO | dot | input | semi | procedureK | main | isK | pragmaK
  | sparkMode | left | onK | right | trueK | falseK | integer | boolean | string
  | colon | assign | equal | unequal | range | notK | andK | orK | thenK
  | elseK | inK | loopK | putLine | readLine | comma | beginK | endK
  | forK | ifK | elsifK | nullK
  deriving DecidableEq, Repr

def Token.spelling : Token → String
  | .withK => "with" | .silverIO => "silver_io" | .dot => "." | .input => "input"
  | .semi => ";" | .procedureK => "procedure" | .main => "main" | .isK => "is"
  | .pragmaK => "pragma" | .sparkMode => "spark_mode" | .left => "(" | .onK => "on"
  | .right => ")" | .trueK => "true" | .falseK => "false" | .integer => "integer"
  | .boolean => "boolean" | .string => "string" | .colon => ":" | .assign => ":="
  | .equal => "=" | .unequal => "/=" | .range => ".." | .notK => "not"
  | .andK => "and" | .orK => "or" | .thenK => "then" | .elseK => "else"
  | .inK => "in" | .loopK => "loop" | .putLine => "put_line" | .readLine => "read_line"
  | .comma => "," | .beginK => "begin" | .endK => "end" | .forK => "for"
  | .ifK => "if" | .elsifK => "elsif" | .nullK => "null"

theorem Token.legal (t : Token) : Names.ValidWord t.spelling := by
  cases t <;> decide

def Token.bytes (t : Token) : Source := t.spelling.toList.map Char.toNat

def Token.word (t : Token) : Bool := Named.letter (t.bytes.headD 0)

structure Span where
  first : Nat := 0
  after : Nat := 0
  deriving DecidableEq, Repr

def Span.Valid (n : Span) (text : Source) : Prop :=
  1 ≤ n.first ∧ n.first < n.after ∧ n.after ≤ text.length + 1

instance (n : Span) (text : Source) : Decidable (n.Valid text) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def next (text : Source) (pos : Nat) : Nat :=
  if 1 ≤ pos ∧ pos ≤ text.length + 1 then Cursor.triviaPosition text pos else 0

theorem next_bounds {text : Source} {pos : Nat} (ok : next text pos ≠ 0) :
    1 ≤ pos ∧ pos ≤ next text pos ∧ next text pos ≤ text.length + 1 := by
  unfold next at *
  split at ok
  · rename_i h
    rw [ite_eq_left h]
    exact ⟨h.1, Cursor.triviaPosition_bounds _ _ h.1 h.2⟩
  · contradiction

private theorem trivia_fixed {text rest : Source} (parsed : Trivia text rest) :
    triviaEnd rest = rest := by
  induction parsed with
  | eof => simp only [triviaEnd]
  | stop _ _ space comment => simp [triviaEnd, space, comment]
  | space _ _ _ _ _ ih => exact ih
  | comment _ _ _ _ _ ih => exact ih

theorem next_twice (text : Source) (pos : Nat) :
    next text (next text pos) = next text pos := by
  by_cases zero : next text pos = 0
  · rw [zero]; simp [next]
  have bound := next_bounds zero
  have good : 1 ≤ next text pos ∧ next text pos ≤ text.length + 1 := by omega
  rw [next, ite_eq_left good]
  have passed : next text pos = Cursor.triviaPosition text pos :=
    ite_eq_left ⟨bound.1, Nat.le_trans bound.2.1 bound.2.2⟩
  rw [passed]
  change Cursor.endPosition text (triviaEnd (Cursor.remaining text (Cursor.triviaPosition text pos))) = _
  rw [Cursor.remaining_triviaPosition, trivia_fixed (trivia_complete _)]
  rfl

def identifier (text : Source) (pos : Nat) : Span :=
  let first := next text pos
  if first = 0 then {} else
  let last := Named.identifierEnd text first
  if last ≠ 0 then ⟨first, last⟩ else {}

theorem identifier_span {text : Source} {pos : Nat} (live : identifier text pos ≠ {}) :
    let n := identifier text pos
    n.Valid text ∧ pos ≤ n.first ∧ n.first = next text pos ∧
      n.after = Named.identifierEnd text n.first := by
  unfold identifier at *
  dsimp only at *
  split at live
  · contradiction
  · rename_i first
    rw [ite_eq_right first]
    split at live
    · rename_i last
      rw [ite_eq_left last]
      exact ⟨⟨Nat.pos_of_ne_zero first, Named.identifierEnd_bounds _ _ last⟩,
        (next_bounds first).2.1, rfl, rfl⟩
    · contradiction

def isWord (text : Source) (n : Span) (t : Token) : Bool :=
  decide (n.Valid text) && Named.nameIs text n.first n.after t.bytes

def sliceMatches (text : Source) (pos : Nat) (t : Token) : Bool :=
  decide (pos + t.bytes.length ≤ text.length + 1) &&
    decide (∀ i : Fin t.bytes.length, Cursor.byteAt text (pos + i.val) = t.bytes[i.val])

def take (text : Source) (pos : Nat) (t : Token) : Nat :=
  let p := next text pos
  if p = 0 then 0
  else if t.word then
    let n := identifier text p
    if isWord text n t then n.after else 0
  else if sliceMatches text p t then p + t.bytes.length else 0

@[simp] theorem next_zero (text : Source) : next text 0 = 0 := by simp [next]
@[simp] theorem take_zero (text : Source) (t : Token) : take text 0 t = 0 := by simp [take]

theorem take_input {text : Source} {pos : Nat} {t : Token}
    (success : take text pos t ≠ 0) : pos ≠ 0 := by
  rintro rfl
  exact success (take_zero _ _)

theorem take_word {text : Source} {pos : Nat} {t : Token} (word : t.word = true)
    (success : take text pos t ≠ 0) :
    let first := Cursor.triviaPosition text pos
    let last := Named.identifierEnd text first
    last ≠ 0 ∧ Named.nameIs text first last t.bytes = true ∧ take text pos t = last := by
  have first : next text pos ≠ 0 := by
    intro h
    simp [take, h] at success
  have limits := next_bounds first
  have p : next text pos = Cursor.triviaPosition text pos :=
    ite_eq_left ⟨limits.1, Nat.le_trans limits.2.1 limits.2.2⟩
  have result : take text pos t =
      if isWord text (identifier text (next text pos)) t then
        (identifier text (next text pos)).after else 0 := by
    simp only [take, first, word, ↓reduceIte]
  rw [result] at success ⊢
  split at success
  · rename_i ok
    have live : identifier text (next text pos) ≠ {} := by
      intro missing
      rw [missing] at success
      exact success rfl
    have span := identifier_span live
    have f := span.2.2.1.trans ((next_twice text pos).trans p)
    have a := span.2.2.2
    rw [f] at a
    have facts := ok
    simp only [isWord, Bool.and_eq_true] at facts
    have hit := facts.2
    rw [a, f] at hit
    rw [ite_eq_left ok]
    exact ⟨a ▸ success, hit, a⟩
  · contradiction

def scan (text : Source) (pos : Nat) (ts : List Token) := ts.foldl (take text) pos

theorem scan_input {text : Source} {pos : Nat} {ts : List Token}
    (success : scan text pos ts ≠ 0) : pos ≠ 0 := by
  induction ts generalizing pos with
  | nil => exact success
  | cons t ts ih => exact take_input (t := t) (ih (pos := take text pos t) success)

def child : List Token := [.withK, .silverIO, .dot, .input, .semi]
def mainHeader : List Token := [.procedureK, .main, .isK]
def modeHeader : List Token := [.pragmaK, .sparkMode, .left]
def modeTail : List Token := [.onK, .right, .semi]

def header (text : Source) : Nat :=
  scan text (scan text (scan text (scan text 1 child) mainHeader) modeHeader) modeTail

theorem header_prefix {text : Source} (valid : Names.ValidText text)
    (allowed : text.all allowedCharacter = true) (success : header text ≠ 0) : Prefix text := by
  unfold header at success
  have childOK := scan_input (scan_input (scan_input success))
  unfold child scan at childOK
  simp only [List.foldl_cons, List.foldl_nil] at childOK
  have marked := take_input (take_input childOK)
  let w := take text 1 .withK
  let io := take text w .silverIO
  change take text io .dot ≠ 0 at marked
  have ioOK : io ≠ 0 := take_input (pos := io) marked
  have wOK : w ≠ 0 := take_input (t := .silverIO) (pos := w) (text := text) ioOK
  obtain ⟨wa, wt, we⟩ := take_word (text := text) (pos := 1) (t := .withK) (by decide) wOK
  have wEnd : w = withAfter text := we
  obtain ⟨ia, it, ie⟩ := take_word (text := text) (t := .silverIO) (pos := w) (by decide) ioOK
  have ioEnd : io = ioAfter text := by rw [show io = _ from ie, wEnd]; rfl
  rw [wEnd] at ia it
  have first : next text io ≠ 0 := by
    intro h
    simp [take, h] at marked
  have b := next_bounds first
  have p : next text io = dot text := by
    rw [next, ite_eq_left (show 1 ≤ io ∧ io ≤ text.length + 1 by omega), ioEnd]
    rfl
  have m : sliceMatches text (dot text) .dot = true := by
    cases bad : sliceMatches text (dot text) .dot
    · simp [take, p, show Token.dot.word = false by decide, bad] at marked
    · rfl
  simp only [sliceMatches, Bool.and_eq_true, decide_eq_true_eq] at m
  have size : dot text + 1 ≤ text.length + 1 := m.1
  exact ⟨valid, allowed, wa, wt, ia, it, Nat.le_of_succ_le_succ size,
    m.2 ⟨0, by decide⟩⟩

end Silver.LocalInput.Scanner
