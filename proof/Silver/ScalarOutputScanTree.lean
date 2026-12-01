module

public import Silver.ScalarOutputEmbeddedText

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement.TextScan
open Compose Initializers Predicate ScalarReadEffects NativeText
open ScalarExpression (SymbolAt)

/-- The successful operand branch supplies exactly the leaf checks made by
Value_At and by the containing scanner's remaining length budget. -/
structure Reader (text : Source) where
  ctx : ParseContext
  integers : Grammar text IntegerOperand
  read : Nat → Atom
  accepts : Parsed TextReading → Atom → Prop
  original : ∀ p, p ≤ text.length + 1 → (read p).after ≠ 0 → (read p).staticLength ≤ maxSourceLength →
    ∃ v, (textAtoms text ctx integers .string).At p v ∧ (read p).after = v.after ∧ accepts v (read p)

abbrev Reader.Tree {text : Source} (r : Reader text) := TextTree r.ctx r.integers r.accepts

/-- At each open group, retain the outer pending primary. An ampersand
retains its completed left sequence until the next primary is complete. -/
inductive Stack {text : Source} (r : Reader text) (root : Nat) : TextPart → Nat → Nat → List Piece → Prop
  | initial : Stack r root .sequence 0 root []
  | first {d p before} : Stack r root .sequence d p before → Stack r root .primary d p before
  | join {d start before v pieces p} : Stack r root .sequence d start before →
    r.Tree .sequence start v pieces → SymbolAt text v.after 38 p → Stack r root .primary d p (before ++ pieces)
  | opened {d p before start} : Stack r root .primary d p before → SymbolAt text p 40 start →
    Stack r root .sequence (d + 1) start before

inductive Scanned {text : Source} (r : Reader text) (root : Nat) : Nat → Nat → List Piece → Prop
  | seq {d start before v pieces} : Stack r root .sequence d start before → r.Tree .sequence start v pieces →
    Scanned r root d v.after (before ++ pieces)

variable {text : Source} {r : Reader text} {root d p : Nat} {before : List Piece}

theorem Stack.bounded {kind} (stack : Stack r root kind d p before) (bound : root ≤ text.length + 1) : p ≤ text.length + 1 := by
  induction stack with
  | initial => exact bound
  | first _ ih => exact ih
  | join _ parsed amp ih => exact (symbol_extent (parsed.extent ih).2 amp).2
  | opened _ token ih => exact (symbol_extent ih token).2

theorem Scanned.bounded (scanned : Scanned r root d p before) (bound : root ≤ text.length + 1) : p ≤ text.length + 1 := by
  cases scanned with
  | seq stack parsed => exact (parsed.extent (stack.bounded bound)).2

theorem Stack.primary {v pieces} (stack : Stack r root .primary d p before) (parsed : r.Tree .primary p v pieces) :
    Scanned r root d v.after (before ++ pieces) := by
  cases stack with
  | first parent => exact .seq parent (.first parsed)
  | join parent left amp => rw [List.append_assoc]; exact Scanned.seq (v := Parsed.binary TextReading.concatenate _ _) parent (.append left amp parsed)

theorem Scanned.join {after} (scanned : Scanned r root d p before) (amp : SymbolAt text p 38 after) :
    Stack r root .primary d after before := by
  cases scanned with
  | seq parent parsed => exact .join parent parsed amp

theorem Scanned.close {after} (scanned : Scanned r root d p before) (nested : d ≠ 0) (token : SymbolAt text p 41 after) :
    Scanned r root (d - 1) after before := by
  cases scanned with
  | seq stack parsed =>
    cases stack with
    | initial => contradiction
    | opened parent opening => exact parent.primary (.group opening parsed token)

def Finished (r : Reader text) (root p : Nat) (pieces : List Piece) : Prop :=
  ∃ v, r.Tree .sequence root v pieces ∧ v.after = p ∧ ¬ ∃ n, SymbolAt text p 38 n

theorem Scanned.finish (scanned : Scanned r root 0 p before) (stop : ¬ ∃ n, SymbolAt text p 38 n) :
    Finished r root p before := by
  cases scanned with
  | seq stack parsed =>
    cases stack with
    | initial => exact ⟨_, by simpa only [List.nil_append] using parsed, rfl, stop⟩

def Active (r : Reader text) (root : Nat) (s : Scan) (before : List Piece) : Prop :=
  if s.needOperand then Stack r root .primary s.depth s.position before else Scanned r root s.depth s.position before

def Matches (r : Reader text) (root : Nat) (s : Scan) (before : List Piece) : Prop :=
  if s.complete then Finished r root s.position before else Active r root s before

private theorem invalid_step {s : Scan} (selected : choose text r.ctx.elaborating s.toExpressionState (r.read s.position).toValueResult = .invalid)
    (positive : (step text r.ctx.elaborating r.read s).position ≠ 0) : False := by
  rw [NativeText.step, selected] at positive
  exact positive rfl

theorem advance {s : Scan} (bounded : root ≤ text.length + 1) (alive : s.position ≠ 0) (running : s.complete = false)
    (positive : (step text r.ctx.elaborating r.read s).position ≠ 0) (active : Active r root s before) :
    Matches r root (step text r.ctx.elaborating r.read s) (before ++ piecesAt text r.ctx.elaborating r.read s) := by
  let atom := r.read s.position
  let action := choose text r.ctx.elaborating s.toExpressionState atom.toValueResult
  by_cases need : s.needOperand = true
  · have stack : Stack r root .primary s.depth s.position before := by simpa [Active, need] using active
    have bound := stack.bounded bounded
    by_cases opening : fixedAfter text s.position "(" false ≠ 0
    · have selected : action = .opened (fixedAfter text s.position "(" false) := by simp [action, choose, alive, running, need, opening]
      dsimp only [action, atom] at selected
      have token : SymbolAt text s.position 40 (fixedAfter text s.position "(" false) :=
        symbol_of_fixed (by decide) (by decide) bound rfl opening
      simpa only [Matches, Active, NativeText.step, piecesAt, selected, Action.update, running, Bool.false_eq_true, ↓reduceIte,
        need, List.append_nil] using (Stack.first (Stack.opened stack token))
    · have missing := Classical.not_not.mp opening
      have used : action = .operand ∧ atom.after ≠ 0 ∧ atom.staticLength ≤ maxSourceLength := by
        have branch : action = .invalid ∨ (action = .operand ∧ atom.after ≠ 0 ∧ atom.staticLength ≤ maxSourceLength) := by
          dsimp only [action, choose]
          simp only [alive, running, Bool.false_eq_true, need, missing, ne_self_iff_false, ↓reduceIte]
          split
          · exact Or.inl rfl
          · rename_i allowed; exact Or.inr ⟨rfl, fun zero => allowed (Or.inl zero), by omega⟩
        exact branch.resolve_left (fun h => invalid_step h positive)
      have noOpen := no_symbol_of_fixed (byte := 40) (by decide) (by decide) missing
      obtain ⟨v, original, ends, accepts⟩ := r.original s.position bound used.2.1 used.2.2
      have parsed : r.Tree .primary s.position v [⟨s.position, atom⟩] := .atom _ noOpen original rfl ends accepts
      have scanned := stack.primary parsed
      have selected := used.1
      dsimp only [action, atom] at selected
      simp only [Matches, Active, NativeText.step, piecesAt, selected, Action.update, running, Bool.false_eq_true, ↓reduceIte]
      rw [ends]
      exact scanned
  · have left : Scanned r root s.depth s.position before := by simpa [Active, need] using active
    have bound := left.bounded bounded
    by_cases amp : fixedAfter text s.position "&" false ≠ 0
    · have selected : action = .join (fixedAfter text s.position "&" false) := by simp [action, choose, alive, running, need, amp]
      dsimp only [action, atom] at selected
      have token : SymbolAt text s.position 38 (fixedAfter text s.position "&" false) :=
        symbol_of_fixed (by decide) (by decide) bound rfl amp
      simpa only [Matches, Active, NativeText.step, piecesAt, selected, Action.update, running, Bool.false_eq_true, ↓reduceIte,
        List.append_nil] using left.join token
    · have missing := Classical.not_not.mp amp
      by_cases nested : fixedAfter text s.position ")" false ≠ 0 ∧ s.depth ≠ 0
      · have selected : action = .closed (fixedAfter text s.position ")" false) := by
          simp [action, choose, alive, running, need, missing, nested.1, nested.2]
        dsimp only [action, atom] at selected
        have token : SymbolAt text s.position 41 (fixedAfter text s.position ")" false) :=
          symbol_of_fixed (by decide) (by decide) bound rfl nested.1
        simpa only [Matches, Active, NativeText.step, piecesAt, selected, Action.update, running, Bool.false_eq_true, ↓reduceIte,
          need, List.append_nil] using left.close nested.2 token
      · by_cases level : s.depth = 0
        · have selected : action = .complete := by simp [action, choose, alive, running, need, missing, level]
          dsimp only [action, atom] at selected
          have stop := no_symbol_of_fixed (byte := 38) (by decide) (by decide) missing
          rw [level] at left
          simpa only [Matches, NativeText.step, piecesAt, selected, Action.update, ↓reduceIte, List.append_nil] using left.finish stop
        · have selected : action = .invalid := by
            simp only [action, choose, alive, running, need, missing, ne_self_iff_false, Bool.false_eq_true, nested, level, ↓reduceIte]
          exact False.elim (invalid_step selected positive)

theorem Trace.finished {s : Scan} {pieces answer} (walk : Trace text r.ctx.elaborating r.read s pieces answer)
    (bounded : root ≤ text.length + 1) (start : Matches r root s before) :
    Finished r root answer.after (before ++ pieces) := by
  induction walk generalizing before with
  | complete _ done => simpa [Matches, done, Scan.result, ExpressionState.result] using start
  | last alive running positive done =>
    have moved := advance bounded alive running positive (by simpa [Matches, running] using start)
    simpa [Matches, done, Scan.result, ExpressionState.result] using moved
  | next alive running positive _ _ _ ih =>
    have moved := advance bounded alive running positive (by simpa [Matches, running] using start)
    simpa only [List.append_assoc] using ih moved

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement.TextScan
