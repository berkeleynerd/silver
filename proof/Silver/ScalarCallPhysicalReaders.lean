module

public import Silver.ScalarCallPhysicalInteger
public import Silver.ScalarCallPhysicalCondition

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Predicate ScalarExpression ScalarExpression.Native OutputReader

variable {file : OriginalFile}

/-- The same physical Integer helper, user-call definition, and condition
worker family are used at every flow and array mode. -/
structure ReaderDeclarations (s : Site file) (a : FlatReader.Physical) (user : FlatReader.UserCall)
    (models : Workers.Models) (out : Workers.Outputs) : Prop where
  integer : ∀ f, s.inputs.valid → Predicate.Native.ValidFlow s.context f → IntegerFrame s a user f
  call : ∀ mode p f kind, file.first ≤ p → s.inputs.outputDomain p f f.count →
    (s.inMode mode).CallBody a out user f p kind
  condition : ∀ mode, ConditionBodies (s.inMode mode) a user models

attribute [local irreducible] reachedSource selectedBodies

theorem Site.integer_at_level (s : Site file) {a f p} (physical : s.IntegerAt a f p)
    (bound : p ≤ file.prefixBytes.length + 1) :
    s.physicalInteger a f p = integerResult s.inputs.effects s.bodies (s.model f) ((s.integers f).read p) := by
  have stable := @reachedSource_unfold file s.context.model s.catalog s.policy.mask s.model s.bodies s.lengths
  apply physical.trans
  exact congrArg (integerResult s.inputs.effects s.bodies (s.model f)) (IntegerNative.grammar_read_eq
    (stable.1.integer s.policy.mode f) (stable.2.integer s.policy.mode f) (Nat.zero_le _) bound)

/-- Strong induction on the remaining original source proves both physical
readers for every legal flow and array mode. The current Integer result is
established before the Boolean relation can use it as a left operand. Its
own function inputs, including Boolean ones, use strictly later positions. -/
theorem physical_readers_from_relations (s : Site file) (tables : Tables s)
    (a : FlatReader.Physical) (user : FlatReader.UserCall) (models : Workers.Models) (out : Workers.Outputs)
    (decls : ReaderDeclarations s a user models out) (verified : Workers.Refinement models out)
    (relations : ∀ mode, (s.inMode mode).RelationsFromIntegers a models)
    (p : Nat) (start : file.first ≤ p) :
    ∀ mode f, s.inputs.outputDomain p f f.count →
      (s.inMode mode).IntegerAt a f p ∧ (s.inMode mode).ConditionAt out f p := by
  have later (q : Nat) (strict : p < q) (bounded : q ≤ file.prefixBytes.length + 1) :
      ∀ mode f, s.inputs.outputDomain q f f.count →
        (s.inMode mode).IntegerAt a f q ∧ (s.inMode mode).ConditionAt out f q :=
    fun mode f legal => physical_readers_from_relations s tables a user models out decls verified relations q
      (Nat.le_trans start (Nat.le_of_lt strict)) mode f ⟨legal.1, bounded, legal.2.2⟩
  have integer (mode : ArrayReadMode) (f : ActiveFlow) (legal : s.inputs.outputDomain p f f.count) :
      (s.inMode mode).IntegerAt a f p := by
    have allowed {q : Nat} (b : q ≤ file.prefixBytes.length + 1) : s.inputs.outputDomain q f f.count :=
      ⟨legal.1, b, legal.2.2.1, rfl⟩
    apply physical_integer_step (s.inMode mode) (tables.inMode mode) a out user f
      ((decls.integer f legal.1 legal.2.2.1).inMode mode) start legal
    · intro q m after b
      exact decls.call m q f .integer (Nat.le_trans start after) (allowed b)
    · intro q m strict b
      exact later q strict b m f (allowed b)
  intro mode facts legal
  refine ⟨integer mode facts legal, ?_⟩
  apply physical_condition_step (s.inMode mode) (tables.inMode mode) a user models out
    (decls.condition mode) verified (relations mode) start _ _ _ facts legal
  · intro q f after domain
    exact decls.call mode q f .boolean (Nat.le_trans start after) domain
  · intro q f m after domain
    rcases Nat.eq_or_lt_of_le after with same | strict
    · subst q; exact integer m f domain
    · exact (later q strict domain.2.1 m f domain).1
  · intro q f strict domain
    exact (later q strict domain.2.1 mode f domain).2
termination_by file.prefixBytes.length + 1 - p
decreasing_by omega

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
