module

public import Silver.ScalarOutputGroupSource
public import Silver.ScalarOutputAtomSource
public import Silver.PredicateNativeState
public import Silver.ScalarCallNativeRepresentation

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.TailContracts
open SourceBridge Precedence

inductive Worker | operators | groups
  deriving DecidableEq

def Worker.name : Worker → String
  | .operators => "read_tail"
  | .groups => "read_closed_groups"

def Worker.model : Worker → String
  | .operators => "tail_model"
  | .groups => "group_tail_model"

def Worker.header : Worker → List String
  | .operators => Helper.tailModel.header
  | .groups => GroupSource.Helper.tail.header

def Worker.argument : Worker → List String
  | .operators => ["level"]
  | .groups => ["additional"]

def Worker.specification (w : Worker) : List String :=
  let value := [w.name] ++ expectedTokens "'Result"
  let lower := expectedTokens "Value.After" ++ (match w with | .operators => [] | .groups => ["+", "1"])
  let rank := match w with | .operators => "18" | .groups => "17"
  w.header ++ expectedTokens "with Global => null, Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Value.After <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog) and then Scalar_Expressions.Valid_Environment (Text, Names) and then Valid_Name_State (Text, Mask_First, Mask_After) and then Array_Bindings.Valid_Metadata (Text, Arrays), Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)), Post => (Runtime =>" ++
    value ++ expectedTokens ".After = 0 or else (" ++ value ++ expectedTokens ".After in" ++ lower ++
    expectedTokens ".. Text'Last + 1 and then" ++ value ++ expectedTokens ".Operands >= Value.Operands), Static =>" ++
    value ++ ["=", w.model, "(", "text", ",", "value", ","] ++ w.argument ++ passedNames ++ passedFrame ++
    expectedTokens ") and then (if Valid_Read_Effect (Catalog, Watch, Value.Reads) then Valid_Result_Reads (Catalog, Watch," ++
    value ++ expectedTokens ".After," ++ value ++ expectedTokens ".Reads))), Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases =>" ++ [rank, ")"]

structure Checked (tokens : List String) : Prop where
  declaration : ∀ w : Worker, functionHeader w.name ";" tokens = some w.specification
  implementation : ∀ w : Worker, functionHeader w.name "is" tokens = some w.header

/-- The catalogue role controls context and flow validity and table equality.
Every role retains the Ada types of
the execution-context mask, catalogue formals, watch, package metadata and
each physical flow interval. -/
def FrameDomain (text : Source) (c : Predicate.Native.Context) (f : AtomSource.Frame) : Prop :=
  f.execContext = c.model ∧ Compose.Expressions.ValidText text ∧
    ValidEnvironment text f.names ∧ (⟨f.maskFirst, f.maskAfter⟩ : Named.NameState).Valid text ∧
    ArrayBindings.ValidTable text f.arrays ∧
    (∀ slot, 0 < slot → slot ≤ ArrayBindings.maxElements → (f.initials slot).Bounded) ∧
    f.declarationCount ≤ Silver.ScalarExpression.maxBindings ∧
    FunctionBindings.ValidMetadata text f.catalog.locals ∧ IntegerSubtypes.ValidEnvironment text f.catalog.subtypes ∧
    f.catalog.library.completed ≤ f.catalog.library.routines.length ∧ f.catalog.library.Typed ∧
    f.facts.count ≤ Silver.ScalarExpression.maxBindings ∧ f.facts.model.scalars.Bounded ∧
    (⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ : PackageBindings.NameSpan).Typed ∧
    ScalarFunctions.Visibility.FormalNamesTyped f.catalog.formals ∧ ScalarReadEffects.WatchedObject.Typed f.watch ∧
    (f.catalog.role ≠ .noUserCalls → Predicate.Native.ValidContext text c ∧ Predicate.Native.ValidFlow c f.facts ∧
      f.names = c.scalarNames ∧ f.arrays = c.arrayTable ∧ f.elaborating = c.elaborating ∧ f.declarationCount = c.declarationCount)

/-- The Ada Natural argument of both current group-tail declarations. -/
abbrev NaturalArgument (n : Nat) : Prop := n ≤ Silver.Integer.maxValue.toNat

def ValueDomain (text : Source) (value : FullResult) : Prop := value.Typed ∧ value.after ≤ text.length + 1

/-- The two functions and their ghost models have independent interpretations.
The postcondition relates their complete records at the same physical frame,
including on invalid cursors and on arbitrary incoming read effects. -/
structure Refines (readers : ReaderCalls frame) (groups : GroupSource.Calls frame) (f : frame) (text : Source) : Prop where
  operators : ∀ value level, ValueDomain text value → readers.tail f text value level = readers.tailModel f text value level
  closedGroups : ∀ value additional, ValueDomain text value → NaturalArgument additional →
    groups.closedGroups f text value additional = groups.tailModel f text value additional

/-- A particular guard mode is kept by the physical reader frame.  No copy of
its result serves as the interpretation of the separate ghost routine. -/
def Verified (readers : ArrayReadMode → ReaderCalls AtomSource.Frame) (groups : ArrayReadMode → GroupSource.Calls AtomSource.Frame) : Prop :=
  ∀ c f text mode, FrameDomain text c f → Refines (readers mode) (groups mode) f text

def operatorLocals (value : FullResult) (level : Level) : Locals :=
  ⟨fun _ => 0, fun _ => value, level, false⟩

def groupState (value : FullResult) (additional : Nat) : GroupSource.State :=
  ⟨0, additional, false, ⟨0, 0⟩, fun _ => value⟩

/-- Interpret the independently supplied ghost function by its checked recursion.
A later native cursor carries the complete, typed Fold_Step result. -/
theorem operator_model {readers : ReaderCalls frame} {f : frame} {text : Source}
    (right : Nat → FullResult) (level : Level)
    (bounded : ∀ p, p ≤ text.length + 1 → (right p).after ≤ text.length + 1)
    (step : ∀ value, ValueDomain text value → readers.fold f text value level = fold text level right value)
    (typed : ∀ value, ValueDomain text value → (readers.fold f text value level).Typed)
    (equation : ∀ value, ValueDomain text value → readers.tailModel f text value level =
      tailModelBody.eval modelPrimitives readers f text (operatorLocals value level))
    (value : FullResult) (domain : ValueDomain text value) : readers.tailModel f text value level = tail text level right value := by
  rw [equation value domain, tailModel_denotation, tail_equation bounded domain.2]
  simp only [operatorLocals, step value domain]
  split
  · rfl
  · rename_i later
    have fit := foldStep_bound (text := text) (level := level) (right := fun p => (right p).toResult)
      bounded (value := value.toResult) domain.2
    rw [← fold_projection] at fit
    have shape := typed value domain
    rw [step _ domain] at shape
    exact operator_model right level bounded step typed equation _ ⟨shape, fit⟩
termination_by text.length + 1 - value.after
decreasing_by
  have limit : (fold text level right value).after ≤ text.length + 1 := by
    change (fold text level right value).toResult.after ≤ _
    rw [fold_projection]
    exact foldStep_bound (text := text) (level := level) (right := fun p => (right p).toResult) bounded domain.2
  omega

/-- Each nonfinal group transfers its concrete step result to the next smaller
natural argument, including its effect and all four value fields. -/
theorem group_model {groups : GroupSource.Calls frame} {f : frame} {text : Source}
    (factor term : Nat → FullResult)
    (step : ∀ value outer, ValueDomain text value → groups.step f text value outer = groupStep text factor term value outer)
    (within : ∀ value outer, ValueDomain text value → ValueDomain text (groups.step f text value outer))
    (equation : ∀ value n, ValueDomain text value → NaturalArgument n → groups.tailModel f text value n =
      GroupSource.tailBody.eval groups f text (groupState value n)) (n : Nat) (value : FullResult)
    (domain : ValueDomain text value) (allowed : NaturalArgument n) : groups.tailModel f text value n = groupTail text factor term n value := by
  induction n generalizing value with
  | zero =>
    rw [equation _ _ domain allowed, GroupSource.tail_denotation]
    simp only [groupState, Nat.lt_irrefl, decide_false, true_or, ↓reduceIte, groupTail, step _ _ domain]
  | succ n ih =>
    rw [equation _ _ domain allowed, GroupSource.tail_denotation]
    simp only [groupState, Nat.zero_lt_succ, decide_true, Nat.succ_ne_zero, false_or, Nat.add_one_sub_one,
      step _ _ domain, groupTail]
    split
    · rfl
    · have valid := within value true domain
      rw [step _ _ domain] at valid
      exact ih _ valid (Nat.le_trans (Nat.le_succ n) allowed)

/-- Apply the executable worker's Static equality only after interpreting its
separate model by the source recurrence. -/
theorem read_tail {readers : ReaderCalls frame} {groups : GroupSource.Calls frame} {f : frame} {text : Source}
    (verified : Refines readers groups f text) (right : Nat → FullResult) (level : Level)
    (bounded : ∀ p, p ≤ text.length + 1 → (right p).after ≤ text.length + 1)
    (step : ∀ value, ValueDomain text value → readers.fold f text value level = fold text level right value)
    (typed : ∀ value, ValueDomain text value → (readers.fold f text value level).Typed)
    (equation : ∀ value, ValueDomain text value → readers.tailModel f text value level =
      tailModelBody.eval modelPrimitives readers f text (operatorLocals value level)) (value : FullResult) (domain : ValueDomain text value) :
    readers.tail f text value level = tail text level right value :=
  (verified.operators _ _ domain).trans (operator_model right level bounded step typed equation value domain)

theorem read_closed_groups {readers : ReaderCalls frame} {groups : GroupSource.Calls frame} {f : frame} {text : Source}
    (verified : Refines readers groups f text) (factor term : Nat → FullResult)
    (step : ∀ value outer, ValueDomain text value → groups.step f text value outer = groupStep text factor term value outer)
    (within : ∀ value outer, ValueDomain text value → ValueDomain text (groups.step f text value outer))
    (equation : ∀ value n, ValueDomain text value → NaturalArgument n → groups.tailModel f text value n =
      GroupSource.tailBody.eval groups f text (groupState value n)) (n : Nat) (value : FullResult) (domain : ValueDomain text value)
    (allowed : NaturalArgument n) :
    groups.closedGroups f text value n = groupTail text factor term n value :=
  (verified.closedGroups _ _ domain allowed).trans (group_model factor term step within equation n value domain allowed)

end Silver.ScalarExpression.Native.OutputReader.TailContracts
