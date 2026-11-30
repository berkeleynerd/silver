module

public import Silver.ScalarCallOccurrenceOperands
public import Silver.ScalarFunctionComposition

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence

def Body.ofDefinition (first : Nat) (earlier : Environment) (definition : Definition) : Body where
  firstFormal := first
  signature := definition.signature
  execute := fun _ => definition.checkedExecute earlier

theorem Body.ofDefinition_sound {earlier : Environment} {definition : Definition} (first : Nat)
    (valid : earlier.Valid) (checked : definition.Checked earlier.signatures) (entryState : State → Prop) :
    (ofDefinition first earlier definition).Sound entryState := by
  intro _ _ values fitting
  have body := definition.execution_sound valid checked values fitting
  exact ⟨definition.execute earlier values, body.2.1, body.1⟩

/-- The actual local definition runs against the prefix at its declaration.
Local and package identities have separate namespaces. -/
def localFrom (earlier : Environment) (first : Nat) : List Definition → Nat → Option Body
  | [], _ | _, 0 => none
  | definition :: rest, index + 1 =>
    if index = 0 then some (Body.ofDefinition first earlier definition) else
      localFrom (earlier.extend definition) (first + definition.signature.formals.length) rest index

theorem localFrom_sound {definitions : List Definition} {earlier : Environment}
    (valid : earlier.Valid) (checked : DefinitionsChecked earlier.signatures definitions)
    (first index : Nat) {body : Body} (found : localFrom earlier first definitions index = some body)
    (entryState : State → Prop) : body.Sound entryState := by
  induction definitions generalizing earlier first index with
  | nil => cases index <;> simp [localFrom] at found
  | cons definition rest ih =>
    cases index with
    | zero => contradiction
    | succ index =>
      simp only [localFrom] at found
      split at found
      · cases found
        exact Body.ofDefinition_sound first valid checked.1 entryState
      · exact ih (earlier.extend_valid valid checked.1) checked.2 _ index found

def bodiesOf (definitions : List Definition) (library : Nat → Option Body) : Bodies
  | .localFunction identity => localFrom .empty 1 definitions identity
  | .packageFunction identity => library identity

theorem bodiesOf_sound {definitions : List Definition} {library : Nat → Option Body}
    (checked : DefinitionsChecked [] definitions) (allowed : Predicate.Flow → State → Prop)
    (packages : ∀ id body, library id = some body → ∀ flow, body.Sound (allowed flow)) :
    ∀ id body, bodiesOf definitions library id = some body → ∀ flow, body.Sound (allowed flow) := by
  intro id body found flow
  cases id with
  | localFunction index => exact localFrom_sound Environment.empty_valid checked 1 index found (allowed flow)
  | packageFunction index => exact packages index body found flow

theorem checked_local_and_package_operands (caller : Caller) {definitions : List Definition}
    {library : Nat → Option Body} {entries : List (Entry Operand)}
    (checked : DefinitionsChecked [] definitions)
    (packages : ∀ id body, library id = some body → ∀ flow, body.Sound (caller.Allows flow))
    (readable : ∀ e ∈ entries, ∀ a ∈ e.written, Operand.Readable caller a.2.value) :
    Agrees caller.Allows (checkAt (operandOps caller) entries (bodiesOf definitions library))
      (evaluateAt (operandOps caller) entries (bodiesOf definitions library)) :=
  checked_execution (operandOps_sound caller) readable (bodiesOf_sound checked caller.Allows packages)

end Silver.ScalarFunctions.Occurrence
