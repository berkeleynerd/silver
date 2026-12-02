module

public import Silver.ScalarInitializerSourceFlow
public import Silver.ScalarOutputArrayAtom
public import Silver.ScalarFlowReader

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.ArrayAtom
open ArrayBindings.InitializerCells

set_option backward.dsimp.instances true

/-- A No_Elements parse reads only the scalar identities in the base table.
Its summary is independent of every physical component interval. -/
theorem subscriptRanges {text : Source} {names : Environment} {arrays : ArrayBindings.Table}
    (capacity : names.length ≤ ArrayBindings.scalarLimit) (cells : Storage) (elaborating : Bool)
    (scalars : Integer.Ranges) {fuel p first after sign} (bound : p ≤ text.length + 1) :
    let read := ArrayGrammar.parseFuel fuel text p names arrays first after sign .noElements
    summarizeIn names (projectRanges arrays.items cells elaborating scalars) read = summarizeIn names scalars read := by
  dsimp only
  cases parsed : ArrayGrammar.parseFuel fuel text p names arrays first after sign .noElements with
  | none => rfl
  | some term =>
    have reads := ArrayGrammar.parseFuel_noElements_readsOnly bound parsed
    have same := term.expression.infer_readsOnly (left := projectRanges arrays.items cells elaborating scalars)
      (right := scalars) reads (fun i active => projectRanges_scalar _ _ _ _ (Nat.le_trans active.2 capacity))
    simp only [summarizeIn, same]

private theorem indexedResult {text : Source} {names : Environment} {arrays : ArrayBindings.Table} {target : Nat}
    (metadata : ArrayBindings.ValidTable text arrays) (cells : Storage) (scalars : Integer.Ranges)
    (bounded : ∀ slot, 0 < slot → slot ≤ ArrayBindings.maxElements → (cells slot).Bounded)
    (member : ArrayBindings.binding arrays.items target ∈ arrays.items)
    (integer : (ArrayBindings.binding arrays.items target).isBoolean = false) (elaborating : Bool)
    (first nameAfter : Nat) (index : Parsed) (before : first ≤ nameAfter) (advance : nameAfter < index.after)
    (within : index.after ≤ text.length + 1)
    (same : index.expression.infer (projectRanges arrays.items cells elaborating scalars) = index.expression.infer scalars) :
    (let sub := summarizeIn names scalars (some index)
     let closed := symbol text sub.after 41
     if closed ≤ nameAfter ∨ sub.operands = maxOperands ∨
          ArrayBindings.contains (ArrayBindings.binding arrays.items target) sub.bounds = false then invalid
     else ⟨closed, readViewBounds arrays.items cells elaborating target sub.bounds, sub.operands + 1, false⟩) =
      summarizeIn names (projectRanges arrays.items cells elaborating scalars)
        (if symbol text index.after 41 ≤ first then none else
          some ⟨symbol text index.after 41, .indexed (ArrayBindings.binding arrays.items target).viewDescriptor index.expression⟩) := by
  have positive : index.after ≠ 0 := by omega
  by_cases closed : symbol text index.after 41 = 0
  · simp only [closed, Nat.zero_le, ↓reduceIte, summarizeIn, positive, false_or]
    split
    · rfl
    · cases index.expression.infer scalars with
      | none => rfl
      | some value => simp only [closed, Nat.zero_le, true_or, ↓reduceIte]
  · have closing := symbol_bounds within closed
    have pastFirst : ¬ symbol text index.after 41 ≤ first := by omega
    have pastName : ¬ symbol text index.after 41 ≤ nameAfter := by omega
    simp only [pastFirst, ↓reduceIte, summarizeIn, positive, closed, leaves, false_or,
      Integer.Expr.infer, same]
    by_cases many : maxOperands < leaves index.expression
    · have more : maxOperands < 1 + leaves index.expression := by omega
      simp [many, more, invalid, symbol, skip]
    · simp only [many, ↓reduceIte]
      cases inferred : index.expression.infer scalars with
      | none => simp [invalid, symbol, skip]
      | some bounds =>
        simp only [Option.bind_some, pastName, false_or]
        by_cases full : leaves index.expression = maxOperands
        · simp [full, maxOperands]
        · have space : ¬maxOperands < 1 + leaves index.expression := by omega
          simp only [full, false_or, space, ↓reduceIte]
          cases inside : ArrayBindings.contains (ArrayBindings.binding arrays.items target) bounds with
          | false =>
            have rejected : Integer.arrayIndexCheck (ArrayBindings.binding arrays.items target).viewDescriptor bounds = false := by
              rw [← ArrayBindings.contains_viewIndexCheck (metadata.member_valid member).2.1.1]
              exact inside
            simp [Integer.arrayReadRange, rejected]
          | true =>
            rw [arrayReadRange_eq metadata cells member integer inside elaborating scalars bounded]
            simp [isStatic, Nat.add_comm]

private theorem projectIf (p : Prop) [Decidable p] (yes no : FullResult) :
    (if p then yes else no).toResult = if p then yes.toResult else no.toResult := by split <;> rfl

theorem valueDenotation {Flow Context Catalog Watch : Type}
    (child : Frame Flow Context Catalog Watch → Source → Nat → Bool → ArrayReadMode → FullResult)
    (f : Frame Flow Context Catalog Watch) (text : Source) (s : State) :
    (implementation.eval (modelCalls child) f text s).toResult =
      let item := ArrayBindings.binding f.arrays.items s.target
      let opened := symbol text s.position 40
      if opened = 0 ∨ item.isBoolean then invalid else
        let sub := (child f text opened true .noElements).toResult
        let closed := symbol text sub.after 41
        if closed ≤ s.position ∨ sub.operands = maxOperands ∨ ArrayBindings.contains item sub.bounds = false then invalid
        else ⟨closed, readViewBounds f.arrays.items f.initials f.elaborating s.target sub.bounds, sub.operands + 1, false⟩ := by
  rw [denotation]
  simp only [projectIf]
  rfl

/-- Read_Array_Atom keeps the parent cells and elaboration flag on its
recursive index call. A successful component uses the hull of those intervals. -/
theorem physicalSubscript {Flow Context Catalog Watch : Type} {text : Source} (f : Frame Flow Context Catalog Watch)
    (child : Frame Flow Context Catalog Watch → Source → Nat → Bool → ArrayReadMode → FullResult)
    (s : State) (first fuel : Nat) (scalars : Integer.Ranges)
    (capacity : f.names.length ≤ ArrayBindings.scalarLimit) (metadata : ArrayBindings.ValidTable text f.arrays)
    (bounded : ∀ slot, 0 < slot → slot ≤ ArrayBindings.maxElements → (f.initials slot).Bounded)
    (member : ArrayBindings.binding f.arrays.items s.target ∈ f.arrays.items)
    (integer : (ArrayBindings.binding f.arrays.items s.target).isBoolean = false)
    (before : first ≤ s.position) (within : s.position ≤ text.length + 1)
    (index : ∀ q, s.position < q → q ≤ text.length + 1 →
      (child f text q true .noElements).toResult =
        summarizeIn f.names (projectRanges f.arrays.items f.initials f.elaborating scalars)
          (ArrayGrammar.parseFuel fuel text q f.names f.arrays f.maskFirst f.maskAfter true .noElements)) :
    (implementation.eval (modelCalls child) f text s).toResult =
      summarizeIn f.names (projectRanges f.arrays.items f.initials f.elaborating scalars)
        (if symbol text s.position 40 = 0 then none else do
          let sub ← ArrayGrammar.parseFuel fuel text (symbol text s.position 40)
            f.names f.arrays f.maskFirst f.maskAfter true .noElements
          let closed := symbol text sub.after 41
          if closed ≤ first then none else
            some ⟨closed, .indexed (ArrayBindings.binding f.arrays.items s.target).viewDescriptor sub.expression⟩) := by
  rw [valueDenotation]
  dsimp only
  simp only [integer, Bool.false_eq_true, or_false]
  split
  · rfl
  · rename_i opened
    have advance := symbol_bounds within opened
    have equivalent := (index _ advance.1 advance.2).trans (subscriptRanges capacity f.initials f.elaborating scalars advance.2)
    rw [equivalent]
    cases parsed : ArrayGrammar.parseFuel fuel text (symbol text s.position 40) f.names f.arrays f.maskFirst f.maskAfter true .noElements with
    | none => rfl
    | some sub =>
      have span := ArrayGrammar.parseFuel_bounds advance.2 parsed
      have reads := ArrayGrammar.parseFuel_noElements_readsOnly advance.2 parsed
      have same := sub.expression.infer_readsOnly (left := projectRanges f.arrays.items f.initials f.elaborating scalars)
        (right := scalars) reads (fun i active => projectRanges_scalar _ _ _ _ (Nat.le_trans active.2 capacity))
      exact indexedResult (names := f.names) metadata f.initials scalars bounded member integer
        f.elaborating first s.position sub before (by omega) span.2 same

end Silver.ScalarExpression.Native.OutputReader.ArrayAtom
