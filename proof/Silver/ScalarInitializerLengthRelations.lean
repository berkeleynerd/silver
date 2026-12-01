module

public import Silver.ScalarCallReachedRelations
public import Silver.ScalarInitializerSourceFlow

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Occurrence.Mixed Predicate Compose Bindings PathFacts

def lengthName (text : Source) (ctx : ParseContext) (p : Nat) : Nat :=
  let first := skipAt text p
  lookupName text ctx.names first (nameAfter text first)

def lengthOperand (text : Source) (ctx : ParseContext) (p : Nat) (literal : Bool) : LengthOperand :=
  let number := IntegerLiteral.read text (skipAt text p)
  if literal = true ∧ number.after ≠ 0 then .literal number.value else .binding (lengthName text ctx p)

private theorem lengthOperand_of_source {text ctx p literal operand value}
    (read : LengthAt text ctx p literal operand value) : lengthOperand text ctx p literal = operand := by
  cases read with
  | number allowed number =>
    have positive := (IntegerLiteral.integer_bounds number).1
    simp [lengthOperand, allowed, IntegerLiteral.read_complete number, show _ ≠ 0 from Nat.ne_of_gt (Nat.zero_lt_of_lt positive)]
  | binding chosen index _ _ _ _ _ _ => simp [lengthOperand, chosen, lengthName, index]

def lengthReading (facts : ActiveFlow) (op : Comparison) (left : Nat) (right : LengthOperand)
    (a b : LengthResult) : ConditionReading :=
  originalCondition (.lengthCompare op left right) ⟨b.after,
    refineFlowBounds facts op a.value b.value true, refineFlowBounds facts op a.value b.value false⟩

/-- Both operands come from Length_At. The relation branch tests the right
cursor for progress and carries precisely the incoming scalar table on each outcome. -/
inductive LengthComparisonAt (text : Source) (ctx : ParseContext) (facts : ActiveFlow) (p : Nat) : ConditionReading → Prop
  | comparison {left right a b} : p ≠ 0 → a.after ≠ 0 →
      LengthAt text ctx p false (.binding left) a →
      LengthAt text ctx (comparisonAt text a.after).after true right b → p < b.after →
      LengthComparisonAt text ctx facts p (lengthReading facts (comparisonAt text a.after).operator left right a b)

def readLengthComparison (text : Source) (ctx : ParseContext) (facts : ActiveFlow) (p : Nat) : Option ConditionReading :=
  let a := lengthAt text ctx p false
  let cmp := comparisonAt text a.after
  let b := lengthAt text ctx cmp.after true
  if p ≠ 0 ∧ a.after ≠ 0 ∧ p < b.after then
    some (lengthReading facts cmp.operator (lengthName text ctx p) (lengthOperand text ctx cmp.after true) a b)
  else none

attribute [local irreducible] Predicate.lengthAt Predicate.comparisonAt

theorem readLengthComparison_iff {text ctx facts p result} (bound : p ≤ text.length + 1) :
    readLengthComparison text ctx facts p = some result ↔ LengthComparisonAt text ctx facts p result := by
  constructor
  · intro read
    unfold readLengthComparison at read
    dsimp only at read
    split at read
    · rename_i ok
      obtain rfl := Option.some.inj read
      have next := comparison_bound text _ (length_bound text ctx p false bound)
      obtain ⟨left, first⟩ := lengthAt_sound bound ok.2.1
      obtain ⟨right, second⟩ := lengthAt_sound next (Nat.ne_of_gt (Nat.zero_lt_of_lt ok.2.2))
      rw [← lengthOperand_of_source first] at first
      rw [← lengthOperand_of_source second] at second
      exact .comparison ok.1 ok.2.1 (by simpa only [lengthOperand, Bool.false_eq_true, false_and, ↓reduceIte] using first) second ok.2.2
    · contradiction
  · rintro ⟨live, nz, left, right, progress⟩
    have index := lengthOperand_of_source left
    simp only [lengthOperand, Bool.false_eq_true, false_and, ↓reduceIte, LengthOperand.binding.injEq] at index
    simp only [readLengthComparison, lengthAt_complete left, lengthAt_complete right, index, lengthOperand_of_source right]
    rw [ite_eq_left ⟨live, nz, progress⟩]

def initializerLengths (text : Source) (ctx : ParseContext) : ConditionGrammar text where
  read := readLengthComparison text ctx
  At := LengthComparisonAt text ctx
  recognizes := readLengthComparison_iff
  bounds := by
    rintro facts p result bounded ⟨_, _, left, right, advanced⟩
    have a := length_bound text ctx p false bounded
    rw [lengthAt_complete left] at a
    have b := length_bound text ctx _ true (comparison_bound text _ a)
    rw [lengthAt_complete right] at b
    exact ⟨advanced, b⟩

private theorem lengthFits {text ctx p literal operand value path}
    (names : ∀ info ∈ ctx.names, info.staticLength ≤ maxSourceLength) (bounded : path.Bounded)
    (read : LengthAt text ctx p literal operand value) : fitsSummary path value.value.summary = true := by
  cases read with
  | number _ number => exact fitsSummary_fixed (IntegerLiteral.integer_bounds number).2.2
  | @binding index info _ _ _ _ found _ _ _ _ _ =>
    have positive : index ≠ 0 := by intro zero; simp [BindingEnvironment.get, zero] at found
    have member : info ∈ ctx.names := List.mem_of_getElem? (by simpa only [BindingEnvironment.get, positive, ↓reduceIte] using found)
    unfold BindingInfo.bound
    split
    · exact fitsSummary_argument bounded
    · exact fitsSummary_fixed (names info member)

theorem initializerLengths_valid {file : OriginalFile} {ctx : ParseContext} {bodies : Bodies}
    (cells : ArrayBindings.InitializerCells.Storage) (names : ∀ info ∈ ctx.names, info.staticLength ≤ maxSourceLength) :
    (initializerLengths file.prefixBytes ctx).Valid ctx (fun f => ArrayBindings.InitializerCells.flow ctx f cells) bodies := by
  rintro p facts reading _ bounded compatible within source
  have span := (initializerLengths _ _).bounds bounded source
  cases source with
  | @comparison left right a b _ _ first second _ =>
    have l := lengthAt_readable first
    have r := lengthAt_readable second
    obtain ⟨info, found⟩ := l.1
    have leftBound : info.bound = a.value := by simpa only [LengthOperand.bound, found, Option.map_some, Option.some.injEq] using l.2
    refine ⟨span.1, span.2, PayloadFacts.atom rfl ⟨⟨info, found⟩, r.1⟩, ?_⟩
    constructor
    · change (if (Condition.lengthCompare _ left right).checkBounds ctx.names.shape ctx.analysis
          (ArrayBindings.InitializerCells.flow ctx facts cells) _ then some _ else none) = _
      simp only [Condition.checkBounds, found, r.2, leftBound, ArrayBindings.InitializerCells.flow_path,
        lengthFits names within first, lengthFits names within second, Bool.and_self, ↓reduceIte]
      apply congrArg some
      funext truth
      cases truth <;> simp only [lengthReading, originalCondition, ConditionReading.result, inheritedCondition,
        outcomeFlows, outcome, Bool.false_eq_true, ↓reduceIte, Condition.refine, refineLength, callerAt, found, r.2, leftBound,
        refineFlowBounds, ArrayBindings.InitializerCells.flow_withPath, ArrayBindings.InitializerCells.flow_path]
    · intro truth; cases truth <;> exact ⟨compatible.count, compatible.immutable⟩
    · intro truth; cases truth <;> exact refineBounds_bounded within _ _ _ _

end Silver.ScalarFunctions.Initializers
