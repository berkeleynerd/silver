module

public import Silver.ScalarCallConditionNativeClassifier
public import Silver.ScalarCallConditionNativeScalarReading
public import Silver.ScalarCallConditionNativeCharacterComparison
public import Silver.ScalarCallConditionNativeStringComparison
public import Silver.ScalarCallConditionNativeBooleanReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Compose Initializers Predicate ScalarReadEffects

/-- Fix the source, native frame and actual earlier declarations once for all
branches, including recursive condition reads at different flow values. -/
structure Site (file : OriginalFile) where
  context : Predicate.Native.Context
  cells : ArrayBindings.InitializerCells.Storage
  catalog : Visibility.Catalog
  policy : NativeInput.Policy
  model : ActiveFlow → Flow
  definitions : List Definition
  packages : List Packages.SummaryRoutineEntry
  capture : ScalarFunctions.Frame

variable {file : OriginalFile}

abbrev Site.inputs (s : Site file) : Workers.Inputs :=
  ⟨file.prefixBytes, s.context, s.cells, s.catalog, s.policy⟩

abbrev Site.bodies (s : Site file) := selectedBodies s.catalog s.definitions s.packages s.capture
abbrev Site.lengths (s : Site file) := initializerLengths file.prefixBytes s.context.model

noncomputable abbrev Site.readers (s : Site file) :=
  reachedSource file s.context.model s.catalog s.policy.mask s.model s.bodies s.lengths

noncomputable abbrev Site.integers (s : Site file) (facts : ActiveFlow) :=
  countedInteger (integerLevel file s.context.model s.catalog s.policy.mask s.context.model.scalarNames
    (s.readers.atFlow s.context.model s.policy.mask s.model s.bodies facts) s.policy.mode)

noncomputable abbrev Site.flags (s : Site file) :=
  reachedFlags file s.context.model s.catalog s.policy.mask s.policy.mode
    (fun f => (s.readers.atFlow s.context.model s.policy.mask s.model s.bodies f).input s.policy.mode)
    (s.readers.integer .noElements) s.model s.bodies

noncomputable abbrev Site.primary (s : Site file) :=
  conditionGroups (s.flags.fallback (validityPrimary file.prefixBytes s.context.model s.policy.mask)) (s.readers.condition s.policy.mode)

noncomputable def Site.option (s : Site file) : RelationKind → ConditionGrammar file.prefixBytes
  | .boolean => conditionComparisons (conditionFactors s.primary)
  | .integer => reachedScalar s.context.model s.integers s.model s.bodies
  | .string => reachedText s.context.model s.integers .string s.model s.bodies
  | .character => reachedText s.context.model s.integers .character s.model s.bodies
  | .length => s.lengths

noncomputable def Site.relations (s : Site file) :=
  ConditionGrammar.selected (relationKind file s.context.model s.catalog s.policy.mask) s.option

/-- Instantiate each callee of Relation_Model with its branch interpretation.
The same Integer reader is used for the scalar operands and text subscripts. -/
noncomputable def Site.calls (s : Site file) (helpers : Native.ScalarHelpers.Calls) : RelationCalls where
  classify := fun _ p => Classifier.eval Classifier.branches file s.context.model s.catalog s.policy.mask p
  integer := fun _ p f => integerResult s.inputs.effects s.bodies (s.model f) ((s.integers f).read p)
  scalarCondition := fun _ p q f l r op =>
    fromScalarCondition (Native.ScalarHelpers.fullScalarCondition helpers file.prefixBytes s.context p q f l r op)
  character := fun _ p f => characterBody.fromReader file.prefixBytes (NativeText.CharacterAtom.read file.prefixBytes s.context.model
    (fun q => integerResult s.inputs.effects s.bodies (s.model f) ((s.integers f).read q))) p f
  string := fun _ p f => NativeText.expression file.prefixBytes s.context.model.elaborating
    (StringWalk.atomAt s.inputs.effects (s.integers f) s.bodies (s.model f)) p

/-- Replacing the complete reached grammar by one more grammar level preserves
its entire reading, including rejection, source tables and both output flows. -/
theorem Site.unfold_condition (s : Site file) (facts : ActiveFlow) {p : Nat} (bound : p ≤ file.prefixBytes.length + 1) :
    (s.readers.condition s.policy.mode).read facts p = (conditionChain s.relations).read facts p := by
  have stable := @reachedSource_unfold file s.context.model s.catalog s.policy.mask s.model s.bodies s.lengths
  apply Option.ext
  intro v
  exact ⟨fun h => ((conditionChain s.relations).recognizes bound).mpr
      (stable.1.condition s.policy.mode (Nat.zero_le _) bound (((s.readers.condition s.policy.mode).recognizes bound).mp h)),
    fun h => ((s.readers.condition s.policy.mode).recognizes bound).mpr
      (stable.2.condition s.policy.mode (Nat.zero_le _) bound (((conditionChain s.relations).recognizes bound).mp h))⟩

private theorem length_selected {calls : RelationCalls} {boolean frame p facts} (entry : p ≠ 0)
    (found : (lengthAt frame.text frame.context p false).after ≠ 0) :
    relationBody.eval calls boolean frame p facts = lengthBody.eval frame p facts (lengthAt frame.text frame.context p false) := by
  have first : ¬(calls.classify frame p = .boolean ∧ (lengthAt frame.text frame.context p false).after = 0) := fun h => found h.2
  simp only [relationBody, RelationBody.eval, ite_eq_right entry, ite_eq_right first, ite_eq_left found]

private theorem boolean_selected {calls : RelationCalls} {boolean frame p facts} (entry : p ≠ 0)
    (missing : (lengthAt frame.text frame.context p false).after = 0) (choice : calls.classify frame p = .boolean) :
    relationBody.eval calls boolean frame p facts = boolean frame p facts := by
  simp [relationBody, RelationBody.eval, entry, choice, missing, ModelPosition.eval]

private theorem character_selected {calls : RelationCalls} {boolean frame p facts} (entry : p ≠ 0)
    (missing : (lengthAt frame.text frame.context p false).after = 0) (choice : calls.classify frame p = .character) :
    relationBody.eval calls boolean frame p facts = if frame.context.pure then invalid facts else calls.character frame p facts := by
  simp [relationBody, RelationBody.eval, entry, choice, missing, ModelPosition.eval, ScalarExpression.Native.fullInvalid, ScalarExpression.invalid]

private theorem string_selected {calls : RelationCalls} {boolean frame p facts} (entry : p ≠ 0)
    (missing : (lengthAt frame.text frame.context p false).after = 0) (choice : calls.classify frame p = .string) :
    relationBody.eval calls boolean frame p facts = if frame.context.pure then invalid facts else stringBody.eval calls.string frame p facts := by
  simp [relationBody, RelationBody.eval, entry, choice, missing, ScalarExpression.Native.fullInvalid, ScalarExpression.invalid]

private theorem string_at {a b : Frame → Nat → ActiveFlow → NativeText.Result} (frame : Frame) (p : Nat) (facts : ActiveFlow)
    (same : ∀ q, a frame q facts = b frame q facts) : stringBody.eval a frame p facts = stringBody.eval b frame p facts := by
  simp only [StringRelationBody.eval, same]

attribute [local irreducible] reachedSource selectedBodies

/-- The original selector checks the length before committing to an operand
kind. Pure bodies reject both textual branches. All successful branches
return the entire cursor, effect mask, count and pair of flows. -/
theorem relation_projection (s : Site file) (helpers : Native.ScalarHelpers.Calls)
    (meaning : Native.ScalarHelpers.PrimitiveMeaning helpers) (definitions : Native.ScalarHelpers.DefinitionEquations helpers)
    (ready : ReachedContext (file := file) s.context.model s.model s.bodies s.lengths)
    (boolean : Relation) (facts : ActiveFlow) {p : Nat} (start : file.first ≤ p)
    (legal : s.inputs.outputDomain p facts facts.count) (zero : (s.model facts).scalars 0 = none)
    (booleans : boolean s.inputs.frame p facts = project s.inputs.effects facts ((s.option .boolean).read facts p)) :
    relationBody.eval (s.calls helpers) boolean s.inputs.frame p facts = project s.inputs.effects facts (s.relations.read facts p) := by
  have bound : p ≤ file.prefixBytes.length + 1 := legal.2.1
  have entry : p ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (OriginalFile.first_pos ready.original) start)
  let calls := s.calls helpers
  let frame := s.inputs.frame
  let choice := calls.classify frame p
  have selected : operandKind file s.context.model s.catalog s.policy.mask p = choice.kind :=
    (Classifier.meaning file s.context.model s.catalog s.policy.mask bound).symm
  change relationBody.eval calls boolean frame p facts = project s.inputs.effects facts
    ((s.option (relationKind file s.context.model s.catalog s.policy.mask p)).read facts p)
  by_cases hasLength : (lengthAt file.prefixBytes s.context.model p false).after ≠ 0
  · rw [relationKind, ite_eq_left hasLength]
    have found : (lengthAt frame.text frame.context p false).after ≠ 0 := hasLength
    exact (length_selected entry found).trans (length_projection (frame := frame) s.inputs.effects facts p entry found)
  have noLength : (lengthAt file.prefixBytes s.context.model p false).after = 0 := Classical.not_not.mp hasLength
  have missing : (lengthAt frame.text frame.context p false).after = 0 := noLength
  rw [relationKind, ite_eq_right hasLength, selected]
  have previous : s.readers.Valid s.context.model s.model s.bodies := by
    unfold Site.readers reachedSource
    exact reachedDepth_valid ready _
  have flow := legal.2.2.1
  have ints : (s.integers facts).Original (callerAt s.context.model) ExpressionActual.integer :=
    (reachedLevel_valid ready previous).integer s.policy.mode facts flow.2.compatible flow.1
  have counted (q v) (ok : (s.integers facts).At q v) : v.value.term.readCount ≤ ScalarExpression.maxOperands := ok.2
  cases pick : choice with
  | boolean =>
    change calls.classify frame p = .boolean at pick
    exact (boolean_selected entry missing pick).trans booleans
  | integer =>
    change calls.classify frame p = .integer at pick
    exact scalar_relation_projection s.context s.cells s.catalog s.policy facts s.model s.bodies s.integers ints counted
      (fun _ _ b parsed => integer_level_target legal.1.2.1.2.2.1.1 b parsed.1) helpers meaning definitions
      legal.1.1 legal.1.2.1 flow zero calls boolean start bound entry pick noLength (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  | character =>
    change calls.classify frame p = .character at pick
    rw [character_selected entry missing pick]
    cases pure : s.context.model.pure with
    | false =>
      rw [ite_eq_right (show ¬ frame.context.pure = true by rw [show frame.context.pure = false from pure]; decide)]
      exact (character_condition_projection s.inputs.effects (s.integers facts) s.bodies s.model facts ready.names ints start bound pure)
    | true =>
      rw [ite_eq_left (show frame.context.pure = true from pure)]
      change invalid facts = project _ _ (readTextCondition _ _ .character _ _ _ _)
      rw [readTextCondition, ite_eq_left pure]; rfl
  | string =>
    change calls.classify frame p = .string at pick
    rw [string_selected entry missing pick]
    cases pure : s.context.model.pure with
    | false =>
      rw [ite_eq_right (show ¬ frame.context.pure = true by rw [show frame.context.pure = false from pure]; decide)]
      let fixed : Frame → Nat → ActiveFlow → NativeText.Result := fun _ q _ => NativeText.expression file.prefixBytes
        s.context.model.elaborating (StringWalk.atomAt s.inputs.effects (s.integers facts) s.bodies (s.model facts)) q
      have same := string_at (a := calls.string) (b := fixed) frame p facts (fun _ => rfl)
      exact same.trans (string_condition_projection frame rfl s.inputs.effects (s.integers facts) s.bodies s.model facts ready.names ints counted start bound pure)
    | true =>
      rw [ite_eq_left (show frame.context.pure = true from pure)]
      change invalid facts = project _ _ (readTextCondition _ _ .string _ _ _ _)
      rw [readTextCondition, ite_eq_left pure]; rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
