module

public import Silver.ScalarCallMixedExecution
public import Silver.ScalarCallMixedBooleanExecution
public import Silver.ScalarInitializerEntries

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence Packages

/-- Both source body forms read a scalar return with the previously declared
result domain. The checked operand retains its original occurrence table. -/
inductive Result where
  | integer (checked : Mixed.CheckedInteger)
  | boolean (checked : Mixed.CheckedBoolean)

def Result.after : Result → Nat
  | .integer checked => checked.original.after
  | .boolean checked => checked.original.after

def Result.evaluate (caller : Caller) (bodies : Bodies) (state : State) : Result → Option Value
  | .integer checked => (checked.evaluate caller bodies state).map Value.integer
  | .boolean checked => (checked.evaluate caller bodies state).map Value.boolean

structure Readers (text : Source) where
  integer : Mixed.Grammar text IntegerOperand
  boolean : Mixed.Grammar text BooleanOperand

structure Readers.Original {file : OriginalFile} (readers : Readers file.prefixBytes) (caller : Caller) : Prop where
  integer : readers.integer.Original caller ExpressionActual.integer
  boolean : readers.boolean.Original caller ExpressionActual.boolean

def readResult (readers : Readers text) (caller : Caller) (bodies : Bodies)
    (position : Nat) (flow : Predicate.Flow) (domain : ScalarType) : Option Result :=
  if position = 0 then none else
  match domain with
  | .integer target => do
    let checked ← Mixed.checkInteger readers.integer caller bodies position flow
    if checked.bounds.isEmpty = false ∧ checked.bounds.included target = true
      then some (.integer checked) else none
  | .boolean => (Mixed.checkBoolean readers.boolean caller bodies position flow).map Result.boolean
  | .array _ => none

def Result.OriginalAt {file : OriginalFile} (readers : Readers file.prefixBytes)
    (caller : Caller) (position : Nat) : Result → Prop
  | .integer checked => readers.integer.At position checked.original ∧
      Mixed.Facts file caller ExpressionActual.integer position checked.original
  | .boolean checked => readers.boolean.At position checked.original ∧
      Mixed.Facts file caller ExpressionActual.boolean position checked.original

theorem readResult_sound {file : OriginalFile} {readers : Readers file.prefixBytes}
    {caller : Caller} {static reached : Bodies} {position flow domain result}
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (original : readers.Original caller) (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ incoming, body.Sound (caller.Allows incoming))
    (accepted : readResult readers caller static position flow domain = some result)
    {state} (allowed : caller.Allows flow state) :
    result.OriginalAt readers caller position ∧
      ∃ value, result.evaluate caller reached state = some value ∧ domain.Contains value := by
  unfold readResult at accepted
  split at accepted
  · contradiction
  · cases domain with
    | array _ => contradiction
    | integer target =>
      obtain ⟨checked, parsed, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      split at accepted
      · rename_i fit
        cases accepted
        obtain ⟨read, source, value, evaluation, contains⟩ :=
          Mixed.checkedInteger_sound started bounded original.integer same safe parsed allowed
        exact ⟨⟨read, source⟩, .integer value, by simp [Result.evaluate, evaluation],
          Integer.Interval.included_sound fit.2 contains⟩
      · contradiction
    | boolean =>
      obtain ⟨checked, parsed, rfl⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨read, source, value, evaluation, _⟩ :=
        Mixed.checkedBoolean_sound started bounded original.boolean same safe parsed allowed
      exact ⟨⟨read, source⟩, .boolean value, by simp [Result.evaluate, evaluation], trivial⟩

/-- An expression function with no local declarations binds each invocation's
actuals into fresh storage. Named array formals use their existing copy layout. -/
def localFrame (formals : List ScalarType) (arguments : List Value) : Frame :=
  bindArguments 0 0 formals arguments
    ⟨bindArrayArguments 1 formals arguments Integer.emptyStore, Boolean.emptyStore⟩

def localCaller (formals : List ScalarType) : Caller :=
  ⟨false, Bindings.emptyShape, parameterAnalysis 0 formals (arrayAnalysis 1 formals .empty),
    parameterBooleans 0 formals {}, fun _ => True⟩

def localFlow (formals : List ScalarType) : Predicate.Flow :=
  ⟨entryContext, (localCaller formals).analysis.declared⟩

theorem localFrame_allows {formals : List ScalarType} {arguments : List Value}
    (fits : ArgumentsFit formals arguments) :
    (localCaller formals).Allows (localFlow formals) (scalarState (localFrame formals arguments)) := by
  refine ⟨trivial, Bindings.empty_fits [], false, entryContext_allows false, ?_⟩
  change Integer.Fits (parameterAnalysis 0 formals (arrayAnalysis 1 formals .empty)).declared
    (localFrame formals arguments).integers
  rw [parameterAnalysis_declared]
  exact bindArguments_fits fits 0 0 _ _ (bindArrayArguments_fits fits 1 .empty _
    (Integer.empty_fits Integer.emptyStore))

def localBody (first : Nat) (signature : Signature) (result : Result) (earlier : Bodies) : Body where
  firstFormal := first
  signature := signature
  execute := fun _ arguments => result.evaluate (localCaller signature.formals) earlier
    (scalarState (localFrame signature.formals arguments))

theorem localBody_sound {file : OriginalFile} {readers : Readers file.prefixBytes}
    {static reached : Bodies} {position signature result} (first : Nat)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (original : readers.Original (localCaller signature.formals))
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ allowed, body.Sound allowed)
    (accepted : readResult readers (localCaller signature.formals) static position
      (localFlow signature.formals) signature.result = some result)
    (entry : State → Prop) : (localBody first signature result reached).Sound entry := by
  intro _ _ arguments fitting
  exact (readResult_sound started bounded original same
    (fun id body present flow => safe id body present _) accepted (localFrame_allows fitting)).2

end Silver.ScalarFunctions.ExpressionFunctions
