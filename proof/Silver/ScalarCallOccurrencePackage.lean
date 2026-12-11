module

public import Silver.ScalarCallOccurrenceBodies
public import Silver.PackagePhasedLibrarySafety

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Packages

def singleResult : List Value → Option Value
  | [value] => some value
  | _ => none

private theorem singleResult_sound {domain : ScalarType} {values : List Value}
    (checked : ArgumentsFit [domain] values) : ∃ value, singleResult values = some value ∧ domain.Contains value := by
  cases values with
  | nil => contradiction
  | cons head tail =>
    cases tail with
    | nil => exact ⟨head, rfl, checked.1⟩
    | cons => exact False.elim checked.2

/-- The private frame comes from the caller's current application state. The
checked body uses the library prefix at its own completion, including for a
zero-argument call. -/
def Body.ofPackage (first : Nat) (signature : Signature) (earlier : SharedEnvironment)
    (definition : RoutineDefinition) (globals : State → Frame) : Body where
  firstFormal := first
  signature := signature
  execute := fun state inputs =>
    (definition.checkedExecute earlier .static (globals state) inputs).bind fun result => singleResult result.2

theorem Body.ofPackage_sound {first : Nat} {signature : Signature} {earlier : SharedEnvironment}
    {schema : StateSchema} {definition : RoutineDefinition} (globals : State → Frame)
    (isFunction : definition.signature = .function signature) (safe : definition.Safe schema earlier)
    (entryState : State → Prop) (privateFits : ∀ state, entryState state → schema.Fits (globals state)) :
    (ofPackage first signature earlier definition globals).Sound entryState := by
  intro state admitted inputs fitting
  change ArgumentsFit signature.formals inputs at fitting
  have executed := safe .static ScalarProcedures.World.static_fits (globals state) (privateFits state admitted) inputs
    (by simpa only [isFunction, RoutineSignature.inputTypes] using fitting)
  obtain ⟨value, returned, typed⟩ := singleResult_sound (by
    simpa only [isFunction, RoutineSignature.outputTypes] using executed.2.1)
  exact ⟨value, by simp only [ofPackage, executed.2.2, Option.bind_some, returned], typed⟩

def formalCount : RoutineSignature → Nat
  | .function signature => signature.formals.length
  | .procedure signature => signature.formals.length

def packageFrom (globals : State → Frame) (earlier : RoutineLibrary) (first : Nat) :
    List PhasedRoutineEntry → Nat → Option Body
  | [], _ | _, 0 => none
  | entry :: rest, index + 1 =>
    if index = 0 then
      match entry.definition.signature with
      | .procedure _ => none
      | .function signature =>
        (entry.definition.inferEffects earlier.effects).bind fun effects =>
          if effects.writes.isEmpty then some (Body.ofPackage first signature earlier.environment entry.definition globals)
          else none
    else
      (earlier.extend entry.definition).bind fun next =>
        packageFrom globals next (first + formalCount entry.definition.signature) rest index

theorem packageFrom_sound {entries : List PhasedRoutineEntry} {earlier : RoutineLibrary}
    {schema : StateSchema} (globals : State → Frame) (safe : PhasedRoutinesSafeFrom schema earlier entries)
    (first index : Nat) {body : Body} (found : packageFrom globals earlier first entries index = some body)
    (entryState : State → Prop) (privateFits : ∀ state, entryState state → schema.Fits (globals state)) :
    body.Sound entryState := by
  induction entries generalizing earlier first index with
  | nil => cases index <;> simp [packageFrom] at found
  | cons entry rest ih =>
    obtain ⟨safeBody, next, extended, safeRest⟩ := safe
    cases index with
    | zero => contradiction
    | succ index =>
      simp only [packageFrom] at found
      split at found
      · cases kind : entry.definition.signature with
        | procedure signature => simp only [kind, reduceCtorEq] at found
        | function signature =>
          simp only [kind, Option.bind_eq_some_iff] at found
          obtain ⟨effects, _, selected⟩ := found
          split at selected
          · cases selected
            exact Body.ofPackage_sound globals kind safeBody entryState privateFits
          · contradiction
      · simp only [extended, Option.bind_some] at found
        exact ih safeRest _ index found

/-- Any successfully selected package function executes with its exact
source-derived earlier environment and preserves every private cell. -/
theorem checkedPackage_preserves {earlier : RoutineLibrary} {definition : RoutineDefinition}
    {effects : Effects} {schema : StateSchema} {frame returned : Frame} {args values : List Value}
    (sourceEffects : earlier.environment.RespectsEffects earlier.effects)
    (inferred : definition.inferEffects earlier.effects = some effects) (readonly : effects.writes = [])
    (safe : definition.Safe schema earlier.environment) (privateFits : schema.Fits frame)
    (fitting : ArgumentsFit definition.signature.inputTypes args)
    (evaluated : definition.checkedExecute earlier.environment .static frame args = some (returned, values)) :
    ∀ cell, readCell returned cell = readCell frame cell := by
  have result := safe .static ScalarProcedures.World.static_fits frame privateFits args fitting
  have pair := Option.some.inj (evaluated.symm.trans result.2.2)
  have frameEq := congrArg Prod.fst pair
  have untouched := definition.execute_changes sourceEffects inferred .static frame args
  rw [readonly] at untouched
  intro cell
  exact (congrArg (fun f => readCell f cell) frameEq).trans (untouched cell (by simp))

theorem program_bodies_sound (caller : Caller) {localDefinitions : List Definition}
    {packages : List PhasedRoutineEntry} {schema : StateSchema} {library : RoutineLibrary}
    (globals : State → Frame)
    (localChecked : DefinitionsChecked [] localDefinitions) (valid : schema.Valid)
    (forms : ∀ entry ∈ packages, entry.Form schema) (packageChecked : checkPhasedLibrary schema packages = some library)
    (privateFits : ∀ state, caller.stateInvariant state → schema.Fits (globals state)) :
    ∀ id body, bodiesOf localDefinitions (packageFrom globals .empty 1 packages) id = some body →
      ∀ flow, body.Sound (caller.Allows flow) := by
  have established := (checkPhasedLibrary_sound valid forms packageChecked).2.2.1
  apply bodiesOf_sound localChecked caller.Allows
  intro index body found flow
  exact packageFrom_sound globals established 1 index found (caller.Allows flow)
    (fun state allowed => privateFits state allowed.1)

theorem checked_program_operands (caller : Caller) {localDefinitions : List Definition}
    {packages : List PhasedRoutineEntry} {schema : StateSchema} {library : RoutineLibrary}
    {entries : List (Entry Operand)} (globals : State → Frame)
    (localChecked : DefinitionsChecked [] localDefinitions) (valid : schema.Valid)
    (forms : ∀ entry ∈ packages, entry.Form schema) (packageChecked : checkPhasedLibrary schema packages = some library)
    (privateFits : ∀ state, caller.stateInvariant state → schema.Fits (globals state))
    (originals : ∀ entry ∈ entries, ∀ arg ∈ entry.written, Operand.Readable caller arg.2.value) :
    let bodies := bodiesOf localDefinitions (packageFrom globals .empty 1 packages)
    Agrees caller.Allows (checkAt (operandOps caller) entries bodies) (evaluateAt (operandOps caller) entries bodies) :=
  checked_execution (operandOps_sound caller) originals
    (program_bodies_sound caller globals localChecked valid forms packageChecked privateFits)

end Silver.ScalarFunctions.Occurrence
