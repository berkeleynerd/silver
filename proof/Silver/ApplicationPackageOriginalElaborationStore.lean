module

public import Silver.ApplicationPackageOriginalValues

@[expose] public section

/-! Values accumulated by original package declaration execution. A new RHS
reads the current two sequences; its evaluated value is appended before the
next declaration. The metadata agreement and every fitting premise are proved
for that execution, rather than supplied separately for individual rows. -/
namespace Silver.ApplicationPackageInitializers
open Compose Compose.Expressions Predicate Packages ApplicationPackageDeclarations
open ApplicationPackageObjectRows
open ScalarFunctions (Actual Value)

structure OrderedValues where
  integers : List Int
  booleans : List Bool
  deriving DecidableEq, Repr

def OrderedValues.empty : OrderedValues := ⟨[], []⟩

/-- This view uses the existing Boolean binding convention, including its
irrelevant index-zero value; positive source indices retain declaration order. -/
def OrderedValues.booleanStore (values : OrderedValues) : Boolean.Store :=
  fun index => values.booleans.getD (index - 1) false

def OrderedValues.state (values : OrderedValues) (strings : Bindings.Values)
    (input : Source) (valid : Bool) : ScalarFunctions.State :=
  ⟨strings, input, valid, Integer.Constants.store values.integers, values.booleanStore⟩

def OrderedValues.Matches (values : OrderedValues) (frame : ParserState) : Prop :=
  values.integers = ScalarExpression.constants frame.scalarNames ∧
    values.booleans = frame.booleanNames.map BooleanBindings.Binding.value

def OrderedValues.Extends (after before : OrderedValues) : Prop :=
  ∃ integers booleans,
    after.integers = before.integers ++ integers ∧
    after.booleans = before.booleans ++ booleans

def OrderedValues.append (values : OrderedValues) : Value → OrderedValues
  | .integer value => {values with integers := values.integers ++ [value]}
  | .boolean value => {values with booleans := values.booleans ++ [value]}
  | .array _ => values

theorem OrderedValues.empty_matches {frame : ParserState}
    (integers : frame.scalarNames = []) (booleans : frame.booleanNames = []) :
    OrderedValues.empty.Matches frame := by
  simp [Matches, empty, integers, booleans, ScalarExpression.constants]

theorem OrderedValues.append_extends (values : OrderedValues) (value : Value) :
    (values.append value).Extends values := by
  cases value with
  | integer value => exact ⟨[value], [], rfl, (List.append_nil _).symm⟩
  | boolean value => exact ⟨[], [value], (List.append_nil _).symm, rfl⟩
  | array _ => exact ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm⟩

theorem OrderedValues.Extends.refl (values : OrderedValues) : values.Extends values :=
  ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm⟩

theorem OrderedValues.Extends.trans {first middle last : OrderedValues}
    (later : last.Extends middle) (earlier : middle.Extends first) : last.Extends first := by
  obtain ⟨lastIntegers, lastBooleans, integers, booleans⟩ := later
  obtain ⟨middleIntegers, middleBooleans, previousIntegers, previousBooleans⟩ := earlier
  refine ⟨middleIntegers ++ lastIntegers, middleBooleans ++ lastBooleans, ?_, ?_⟩
  · rw [integers, previousIntegers, List.append_assoc]
  · rw [booleans, previousBooleans, List.append_assoc]

theorem OrderedValues.Matches.booleanStore {values : OrderedValues} {frame : ParserState}
    (matching : values.Matches frame) :
    values.booleanStore = BooleanBindings.initialValues frame.booleanNames := by
  funext index
  simp only [OrderedValues.booleanStore, matching.2, BooleanBindings.initialValues,
    BooleanBindings.binding, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases frame.booleanNames[index - 1]? <;> rfl

theorem OrderedValues.Matches.fitting {values : OrderedValues} {frame : ParserState}
    (matching : values.Matches frame)
    (elaborated : ScalarExpression.ElaboratedEnvironment frame.scalarNames)
    (text : Source) (info : PackageBindings.Metadata) (strings : Bindings.Values)
    (input : Source) (valid : Bool) :
    ElaborationStore text frame info (values.state strings input valid) := by
  change Integer.Fits (ScalarExpression.ranges frame.scalarNames) (Integer.Constants.store values.integers) ∧
    BooleanBindings.KnownFits frame.booleanNames values.booleanStore
  constructor
  · rw [matching.1, ScalarExpression.static_ranges elaborated]
    exact Integer.Constants.fits _
  · rw [matching.booleanStore]
    exact BooleanBindings.initialValues_fits _

theorem OrderedValues.append_seed_matches {reader : BooleanElaboration.Native.Reader}
    {text : Source} {frame : ParserState} {info : PackageBindings.Metadata} {out : ObjectResult}
    {values : OrderedValues}
    (parsed : objectStep (modelObjectCalls reader) text frame info false = out)
    (present : out.frame.position ≠ 0) (matching : values.Matches frame) :
    (values.append (objectConstantSeed out).value).Matches out.frame := by
  obtain ⟨storage, _, _⟩ := objectStep_storage parsed present
  cases kind : out.mark.kind with
  | integer =>
    obtain ⟨_, integers, booleans⟩ := storage.integerStorage kind
    simp only [Matches, objectConstantSeed, kind, ConstantSeed.value, append]
    change values.integers ++ [out.initialBounds.lower] = ScalarExpression.constants out.frame.scalarNames ∧
      values.booleans = out.frame.booleanNames.map BooleanBindings.Binding.value
    rw [integers, booleans]
    constructor
    · simpa only [initializerBase, Bool.false_eq_true, ite_false,
        ScalarExpression.constants, List.map_append, List.map_cons, List.map_nil] using
        congrArg (fun previous => previous ++ [out.initialBounds.lower]) matching.1
    · exact matching.2
  | boolean =>
    obtain ⟨_, booleans, integers⟩ := storage.booleanStorage kind
    simp only [Matches, objectConstantSeed, kind, ConstantSeed.value, append]
    change values.integers = ScalarExpression.constants out.frame.scalarNames ∧
      values.booleans ++ [out.booleanValue] = out.frame.booleanNames.map BooleanBindings.Binding.value
    rw [integers, booleans]
    constructor
    · exact matching.1
    · simpa only [initializerBase, Bool.false_eq_true, ite_false,
        List.map_append, List.map_cons, List.map_nil] using
        congrArg (fun previous => previous ++ [out.booleanValue]) matching.2

/-- The complete single-object contract uses the actual preappend state for
the original RHS and retains both kinds' previous values. String/input fields
remain universally quantified; no per-object runtime fitting fact is an input. -/
theorem OriginalValueAt.ordered_step {reader : BooleanElaboration.Native.Reader}
    {text : Source} {frame : ParserState} {info : PackageBindings.Metadata}
    {out : ObjectResult} {expression : Actual} {values : OrderedValues}
    (source : OriginalValueAt text frame info out expression)
    (parsed : objectStep (modelObjectCalls reader) text frame info false = out)
    (present : out.frame.position ≠ 0) (matching : values.Matches frame)
    (elaborated : ScalarExpression.ElaboratedEnvironment frame.scalarNames)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    let state := values.state strings input valid
    let value := expression.evaluate state
    ElaborationStore text frame info state ∧
      value = (objectConstantSeed out).value ∧
      (values.append value).Matches out.frame ∧
      ScalarExpression.ElaboratedEnvironment out.frame.scalarNames ∧
      (values.append value).Extends values := by
  dsimp only
  have fitting := matching.fitting elaborated text info strings input valid
  have evaluated := source.evaluate _ fitting
  refine ⟨fitting, evaluated, ?_, object_global_elaborated reader text frame info elaborated parsed present,
    values.append_extends _⟩
  rw [evaluated]
  exact values.append_seed_matches parsed present matching

end Silver.ApplicationPackageInitializers
