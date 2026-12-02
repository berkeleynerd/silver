module

public import Silver.ScalarCallPhysicalReaders
public import Silver.ScalarCallConditionNativePhysicalRelations
public import Silver.ScalarCallConditionNativePhysicalText

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Predicate ScalarExpression ScalarExpression.Native OutputReader NativeText

variable {file : OriginalFile}

/-- Literal callees of Relation_Model on this frame. The scalar comparison
and classifier use their source bodies. Both text readers and the scalar
operands call the very same executable Integer reader. -/
def Site.physicalRelations (s : Site file) (a : FlatReader.Physical) (helpers : Predicate.Native.ScalarHelpers.Calls)
    (strings : ActiveFlow → WorkerSource.Calls) : RelationCalls where
  classify := fun _ q => Classifier.eval Classifier.branches file s.context.model s.catalog s.policy.mask q
  integer := fun _ q f => s.physicalInteger a f q
  scalarCondition := fun _ p q f l r op =>
    fromScalarCondition (Predicate.Native.ScalarHelpers.fullScalarCondition helpers file.prefixBytes s.context p q f l r op)
  character := fun _ q f => characterBody.fromReader file.prefixBytes
    (CharacterAtom.read file.prefixBytes s.context.model (s.physicalInteger a f)) q f
  string := fun _ q f => (strings f).expression q

/-- The physical Relation_Model body and the original String scanner's
own equations and return contracts. Every callback uses the incoming flow
and the same current policy as the invocation. -/
structure RelationBodies (s : Site file) (a : FlatReader.Physical) (helpers : Predicate.Native.ScalarHelpers.Calls)
    (models : Workers.Models) (strings : ActiveFlow → WorkerSource.Calls) : Prop where
  relation : ∀ p f, s.inputs.outputDomain p f f.count →
    models.read .relation s.inputs.frame p f =
      relationBody.eval (s.physicalRelations a helpers strings) (models.read .booleanRelation) s.inputs.frame p f
  text : ∀ f, s.inputs.valid → Predicate.Native.ValidFlow s.context f →
    WorkerSource.Equations (strings f) file.prefixBytes s.context.model.elaborating
      (fun q => ValueAtom.read file.prefixBytes s.context.model q (s.physicalInteger a f))
  returns : ∀ f, s.inputs.valid → Predicate.Native.ValidFlow s.context f → WorkerSource.Returns (strings f) file.prefixBytes

private theorem string_fixed (reader : Frame → Nat → ActiveFlow → NativeText.Result) (frame : Frame)
    (p : Nat) (facts : ActiveFlow) :
    stringBody.eval reader frame p facts = stringBody.eval (fun _ q _ => reader frame q facts) frame p facts := rfl

attribute [local irreducible] reachedSource selectedBodies StringRelationBody.eval

theorem RelationBodies.from_integers {s : Site file} {a helpers models strings}
    (bodies : RelationBodies s a helpers models strings) (tables : Tables s)
    (meaning : Predicate.Native.ScalarHelpers.PrimitiveMeaning helpers)
    (definitions : Predicate.Native.ScalarHelpers.DefinitionEquations helpers) :
    s.RelationsFromIntegers a models := by
  intro p facts start legal same booleans
  have previous : s.readers.Valid s.context.model s.model s.bodies := by
    unfold Site.readers reachedSource
    exact reachedDepth_valid tables.ready _
  have ints : (s.integers facts).Original (callerAt s.context.model) ExpressionActual.integer :=
    (reachedLevel_valid tables.ready previous).integer s.policy.mode facts legal.2.2.1.2.compatible legal.2.2.1.1
  have suffix : IntegerSuffix file.prefixBytes p (s.physicalInteger a facts)
      (fun q => integerResult s.inputs.effects s.bodies (s.model facts) ((s.integers facts).read q)) :=
    fun q after bound => s.integer_at_level (same q after bound) bound
  apply (bodies.relation p facts legal).trans
  apply relation_from_branches s helpers meaning definitions tables.ready (s.physicalRelations a helpers strings)
    (models.read .booleanRelation) facts start legal (tables.zero facts legal.2.2.1) rfl suffix
    (fun _ _ _ _ _ => rfl) _ _ booleans
  · exact physical_character_branch s.inputs.effects (s.integers facts) s.bodies (s.model facts)
      tables.ready.names ints facts p start legal.2.1 (s.physicalInteger a facts) suffix
  · have pair := @physical_string_branch file s.inputs.frame rfl s.inputs.effects (s.integers facts) s.bodies
      (s.model facts) tables.ready.names ints facts p start legal.2.1 (s.physicalInteger a facts) (strings facts)
      (bodies.text facts legal.1 legal.2.2.1) (bodies.returns facts legal.1 legal.2.2.1) suffix
    exact (string_fixed (s.physicalRelations a helpers strings).string s.inputs.frame p facts).trans
      (pair.trans (string_fixed (s.calls helpers).string s.inputs.frame p facts).symm)

section

variable (s : Site file) (tables : Tables s)
    (a : FlatReader.Physical) (user : FlatReader.UserCall) (helpers : Predicate.Native.ScalarHelpers.Calls)
    (models : Workers.Models) (out : Workers.Outputs) (strings : ArrayReadMode → ActiveFlow → WorkerSource.Calls)
    (decls : ReaderDeclarations s a user models out) (verified : Workers.Refinement models out)
    (meaning : Predicate.Native.ScalarHelpers.PrimitiveMeaning helpers)
    (definitions : Predicate.Native.ScalarHelpers.DefinitionEquations helpers)
    (relations : ∀ m, RelationBodies (s.inMode m) a helpers models (strings m))

include tables decls verified meaning definitions relations

/-- The actual Integer expression and executable condition worker return
their complete reached source readings. The hypotheses interpret the native
declarations and their independently discharged return contracts at the
physical frame; the mixed grammar equalities follow for all original cursors. -/
theorem physical_readers
    (p : Nat) (facts : ActiveFlow) (count : Nat) (start : file.first ≤ p)
    (legal : s.inputs.outputDomain p facts count) :
    s.IntegerAt a facts p ∧
      out.read .condition s.inputs p facts count = project s.inputs.effects facts ((s.readers.condition s.policy.mode).read facts p) := by
  have result := physical_readers_from_relations s tables a user models out decls verified
    (fun m => (relations m).from_integers (tables.inMode m) meaning definitions) p start s.policy.mode facts
    ⟨legal.1, legal.2.1, legal.2.2.1, rfl⟩
  exact ⟨result.1, legal.2.2.2.symm ▸ result.2⟩

/-- The original argument helper chooses an Integer, a Boolean, or a nominal
array from its actual formal. Both scalar branches use the physical workers
with their complete effects; nominal selection retains the source mask. -/
theorem physical_input (formal : FunctionBindings.Formal) (p : Nat) (facts : ActiveFlow) (start : file.first ≤ p)
    (legal : s.inputs.outputDomain p facts facts.count) :
    NativeInput.implementation.eval (s.physicalInputs a out facts) formal p =
      NativeInput.projected s.inputs.effects ((s.actualGrammar facts).read formal p) := by
  obtain ⟨integer, boolean⟩ := physical_readers s tables a user helpers models out strings decls verified
    meaning definitions relations p facts facts.count start legal
  exact s.input_at integer boolean formal legal.2.1

/-- Read_Integer_Expression also interprets its full formal Allow_Sign
domain on the same physical frame. Its recursive callbacks retain their
actual default, including Boolean arguments nested inside Integer calls. -/
theorem physical_expression (p : Nat) (facts : ActiveFlow) (sign : Bool) (start : file.first ≤ p)
    (legal : s.inputs.outputDomain p facts facts.count) :
    a.expressionAt (s.integerFrame facts) file.prefixBytes p sign s.policy.mode =
      integerResult s.inputs.effects s.bodies (s.model facts)
        ((integers (IntegerNative.reachedPrimary file s.context.model s.catalog s.policy.mask s.model
          s.bodies s.lengths s.policy.mode facts) sign).read p) := by
  have allowed {q : Nat} (b : q ≤ file.prefixBytes.length + 1) : s.inputs.outputDomain q facts facts.count :=
    ⟨legal.1, b, legal.2.2.1, rfl⟩
  apply physical_expression_step s tables a out user facts (decls.integer facts legal.1 legal.2.2.1) sign start legal
  · intro q m after bound
    exact decls.call m q facts .integer (Nat.le_trans start after) (allowed bound)
  · intro q m later bound
    exact physical_readers_from_relations s tables a user models out decls verified
      (fun n => (relations n).from_integers (tables.inMode n) meaning definitions)
      q (Nat.le_trans start (Nat.le_of_lt later)) m facts (allowed bound)

end

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
