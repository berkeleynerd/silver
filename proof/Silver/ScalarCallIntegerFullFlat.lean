module

public import Silver.ScalarCallIntegerFullReached
public import Silver.ScalarInitializerFlatExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Predicate ScalarExpression ScalarExpression.Native ScalarExpression.Precedence
open ScalarExpression.Native.OutputReader

theorem grammar_cursor {file : OriginalFile} (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (g : Grammar file.prefixBytes IntegerOperand) {low p : Nat} (start : low ≤ p)
    (bound : p ≤ file.prefixBytes.length + 1) :
    FlatReader.CursorFrom file.prefixBytes low (integerResult origin bodies flow (g.read p)).after := by
  cases found : g.read p with
  | none => exact Or.inl rfl
  | some v =>
    obtain rejected | same := result_cursor origin bodies flow v
    · rw [rejected]; exact Or.inl rfl
    · rw [same]
      have span := g.bounds bound ((g.recognizes bound).mp found)
      exact Or.inr ⟨by omega, span.2⟩

section
variable {file : OriginalFile} {ctx : ParseContext} {catalog mask model bodies lengths}
variable (ready : ReachedContext (file := file) ctx model bodies lengths)
variable (watch : ScalarReadEffects.WatchedObject) (facts : ActiveFlow)
variable (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
variable (path : facts.path.Bounded)

local notation "origin" => (ReadEffects.Context.mk ctx catalog watch)
local notation "readers" => (reachedSource file ctx catalog mask model bodies lengths)
local notation "primaryAt" => (reachedPrimary file ctx catalog mask model bodies lengths)
local notation "sourceResult" => (fun mode q => integerResult origin bodies (model facts) (Grammar.read (ReachedReaders.integer readers mode facts) q))
local notation "primaryResult" => (fun mode q => integerResult origin bodies (model facts) (Grammar.read (primaryAt mode facts) q))

include ready compatible path

theorem reached_group (mode : ArrayReadMode) {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    OutputReader.group file.prefixBytes (OutputReader.factor file.prefixBytes (primaryResult mode))
      (OutputReader.term file.prefixBytes (primaryResult mode))
      (fun q => OutputReader.expression file.prefixBytes (primaryResult mode) q true) p bound =
        fullCloseResult file.prefixBytes (sourceResult mode p) := by
  have opens := openings_bounds file.prefixBytes p 0 bound
  have inside := reached_expression (catalog := catalog) (mask := mask) ready watch mode facts compatible path (p := (openings file.prefixBytes p 0 bound).position)
    (by omega) opens.2.1
  unfold OutputReader.group
  dsimp only
  rw [inside]
  have full :
      (if (sourceResult mode (openings file.prefixBytes p 0 bound).position).after = 0 then fullInvalid
       else OutputReader.groupTail file.prefixBytes (OutputReader.factor file.prefixBytes (primaryResult mode))
         (OutputReader.term file.prefixBytes (primaryResult mode)) (openings file.prefixBytes p 0 bound).additional
         (sourceResult mode (openings file.prefixBytes p 0 bound).position)) =
      OutputReader.groupTail file.prefixBytes (OutputReader.factor file.prefixBytes (primaryResult mode))
         (OutputReader.term file.prefixBytes (primaryResult mode)) (openings file.prefixBytes p 0 bound).additional
         (sourceResult mode (openings file.prefixBytes p 0 bound).position) := by
    split
    · rename_i failed
      exact (OutputReader.groupTail_zero_input failed).symm
    · rfl
  rw [full]
  exact grouped_source origin bodies (model facts)
    (reachedAtom file ctx catalog mask model bodies lengths mode facts) (ReachedReaders.integer readers mode facts)
    (reached_primary_original ready mode facts compatible path)
    (fun _ _ bounded => reached_result_unfold watch mode facts bounded) p start bound

/-- Once the original atom cases agree, the complete physical primary agrees
by strict source-suffix induction. The premise for an indexed atom is supplied
from this induction, never assumed for its current or earlier cursor. -/
theorem flat_primary (user : FlatReader.UserCall) (frame : FlatReader.Frame)
    (users : FlatReader.UserCursor user frame file.prefixBytes)
    (metadata : ArrayBindings.ValidTable file.prefixBytes frame.arrays)
    (lower : Nat) (first : file.first ≤ lower)
    (atoms : ∀ q mode, lower ≤ q → q ≤ file.prefixBytes.length + 1 →
      (∀ i, q < i → i ≤ file.prefixBytes.length + 1 →
        FlatReader.read user frame file.prefixBytes i true .noElements = sourceResult .noElements i) →
      AtomSource.evaluate (AtomSource.modelCalls user (OutputReader.indexAt (FlatReader.read user)))
        frame file.prefixBytes q mode =
      integerResult origin bodies (model facts) ((reachedAtom file ctx catalog mask model bodies lengths mode facts).read q))
    (p : Nat) (mode : ArrayReadMode) (start : lower ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    FlatReader.primary user frame file.prefixBytes mode p = primaryResult mode p := by
  have later (m) : FlatReader.From true file.prefixBytes (p + 1)
      (FlatReader.primary user frame file.prefixBytes m) (primaryResult m) := by
    intro q after bounded
    exact ⟨flat_primary user frame users metadata lower first atoms q m (by omega) bounded,
      grammar_cursor origin bodies (model facts) (primaryAt m facts) after bounded⟩
  rw [FlatReader.primary_body user users metadata bound]
  unfold FlatReader.primaryStep
  by_cases opened : symbol file.prefixBytes p 40 = 0
  · simp only [opened, ↓reduceIte]
    have child (q : Nat) (after : p < q) (bounded : q ≤ file.prefixBytes.length + 1) :
        FlatReader.read user frame file.prefixBytes q true .noElements = sourceResult .noElements q := by
      exact (FlatReader.Matches.expressionAt (later .noElements) q (by omega) bounded true).same.trans
        (reached_expression ready watch .noElements facts compatible path (by omega) bounded)
    refine (atoms p mode start bound child).trans ?_
    change _ = integerResult origin bodies (model facts)
      ((groups (reachedAtom file ctx catalog mask model bodies lengths mode facts)
        (ReachedReaders.integer readers mode facts) (IntegerOperand.unary .grouped)).read p)
    simp only [groups, opened, ↓reduceIte]
  · simp only [opened, ↓reduceIte]
    have extent := symbol_bounds bound opened
    rw [FlatReader.groupAt_eq _ _ _ _ extent.2]
    rw [(FlatReader.Matches.groupAt (later mode) _ (by omega) extent.2).same,
      reached_group ready watch facts compatible path mode (by omega) extent.2]
    change _ = integerResult origin bodies (model facts)
      ((groups (reachedAtom file ctx catalog mask model bodies lengths mode facts)
        (ReachedReaders.integer readers mode facts) (IntegerOperand.unary .grouped)).read p)
    simp only [groups, opened, ↓reduceIte]
    apply close_projection
    intro v found
    have span := (ReachedReaders.integer readers mode facts).bounds extent.2
      (((ReachedReaders.integer readers mode facts).recognizes extent.2).mp found)
    omega
termination_by file.prefixBytes.length + 1 - p
decreasing_by omega

/-- Both leading-sign modes preserve all native return fields. The source
cursor of each called primary is at or after this invocation's lower bound. -/
theorem flat_expression (user : FlatReader.UserCall) (frame : FlatReader.Frame)
    (users : FlatReader.UserCursor user frame file.prefixBytes)
    (metadata : ArrayBindings.ValidTable file.prefixBytes frame.arrays)
    (lower : Nat) (first : file.first ≤ lower)
    (atoms : ∀ q mode, lower ≤ q → q ≤ file.prefixBytes.length + 1 →
      (∀ i, q < i → i ≤ file.prefixBytes.length + 1 →
        FlatReader.read user frame file.prefixBytes i true .noElements = sourceResult .noElements i) →
      AtomSource.evaluate (AtomSource.modelCalls user (OutputReader.indexAt (FlatReader.read user)))
        frame file.prefixBytes q mode =
      integerResult origin bodies (model facts) ((reachedAtom file ctx catalog mask model bodies lengths mode facts).read q))
    (p : Nat) (sign : Bool) (mode : ArrayReadMode) (start : lower ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    FlatReader.read user frame file.prefixBytes p sign mode =
      integerResult origin bodies (model facts) ((integers (primaryAt mode facts) sign).read p) := by
  have primaries : FlatReader.From true file.prefixBytes lower
      (FlatReader.primary user frame file.prefixBytes mode) (primaryResult mode) := by
    intro q atStart bounded
    exact ⟨flat_primary ready watch facts compatible path user frame users metadata lower first atoms q mode atStart bounded,
      grammar_cursor origin bodies (model facts) (primaryAt mode facts) atStart bounded⟩
  exact (FlatReader.Matches.expressionAt primaries p start bound sign).same.trans
    (expression_projection origin bodies (model facts) _ (reached_primary_original ready mode facts compatible path)
      (by omega) bound sign)

end
end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
