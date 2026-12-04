module

public import Silver.ProcedureHeaderAdmission

@[expose] public section

/-! A procedure signature is appended only after locals, input bindings,
source-written output initialization, ordinary body and closing name succeed.
The body sees exactly the earlier function and procedure signature prefixes. -/
namespace Silver.Compose
open Named

def procedureBodyAt (text : Source) (outer frame : ParserState) (first after : Nat)
    (arguments : Bool) : ParserState :=
  let locals := functionLocals text frame arguments
  if locals.position = 0 then invalidState else
  let count := procedureFormalCount frame
  let bound := if count = 0 then locals else procedureInputFrame text locals
  if bound.position = 0 then invalidState else
  let start := {bound with position := fixedAfter text bound.position "begin" true}
  let ready := if count = 0 then start else procedurePrefix text start locals.scalarNames.length
  if ready.position = 0 then invalidState else
  let context := {Predicate.contextOf ⟨ready, false, false⟩ with declarationCount := locals.scalarNames.length}
  let initialized := decide (ready.position > start.position)
  let scan := Predicate.bodyOf ⟨ready, initialized, false⟩
  let bodyResult := if initialized then
      Predicate.bodyTail text context scan .endOnly frame.functions frame.procedures
    else Predicate.readBody text context scan .endOnly frame.functions frame.procedures
  let endFirst := skipAt text (fixedAfter text bodyResult.position "end" true)
  let endAfter := nameAfter text endFirst
  let following := fixedAfter text endAfter ";" false
  if bodyResult.position = 0 ∨ endFirst = 0 ∨ endAfter ≤ endFirst ∨
      !equalName text first after endFirst endAfter ∨ following ≤ outer.position then invalidState else
  {outer with
    position := following
    procedures := ProcedureBindings.append frame.procedures ⟨first, after, frame.firstProcedureParameter,
      count, {}⟩
    «hiding» := hideName text outer.hiding first after
    assignedInFunctions := outer.assignedInFunctions || bodyResult.assigned
    subtypeNames := {outer.subtypeNames with hiddenCalls := outer.subtypeNames.hiddenCalls.add text first after}}

def procedureNameFirst (text : Source) (state : ParserState) : Nat :=
  skipAt text (fixedAfter text state.position "procedure" true)

def procedureNameAfter (text : Source) (state : ParserState) : Nat := nameAfter text (procedureNameFirst text state)

def procedureHeaderOpen (text : Source) (state : ParserState) : Nat :=
  fixedAfter text (procedureNameAfter text state) "(" false

def procedureHeaderRejected (text : Source) (state : ParserState) (arguments : Bool) : Prop :=
  fixedAfter text state.position "procedure" true = 0 ∨
    state.pure ∨
    !newNameAllowed text state (procedureNameFirst text state) (procedureNameAfter text state) arguments ∨
    state.procedures.items.length = ProcedureBindings.maxProcedures ∨
    (procedureHeaderOpen text state ≠ 0 ∧ state.procedures.parameters.length = ProcedureBindings.maxFormals)

instance (text : Source) (state : ParserState) (arguments : Bool) :
    Decidable (procedureHeaderRejected text state arguments) := inferInstanceAs (Decidable (_ ∨ _))

def procedureHeaderInitial (text : Source) (state : ParserState) : ParserState :=
  {initialState with
    position := if procedureHeaderOpen text state = 0 then procedureNameAfter text state else procedureHeaderOpen text state,
    pure := true,
    contextFirst := state.contextFirst, packageFirst := state.packageFirst,
    packageAfter := state.packageAfter,
    subtypeNames := state.subtypeNames, functions := state.functions, procedures := state.procedures,
    arrayNames := {types := state.arrayNames.types},
    «hiding» := hideName text (hiddenOuter text state) (procedureNameFirst text state) (procedureNameAfter text state),
    firstProcedureParameter := if procedureHeaderOpen text state = 0 then 0 else state.procedures.parameters.length + 1}

def procedureHeaderParameters (text : Source) (state : ParserState) (arguments : Bool) : ParserState :=
  if procedureHeaderOpen text state = 0 then procedureHeaderInitial text state
  else procedureParametersAt text (procedureHeaderInitial text state) arguments

def procedureHeaderFrame (text : Source) (state : ParserState) (arguments : Bool) : ParserState :=
  {procedureHeaderParameters text state arguments with
    position := fixedAfter text (procedureHeaderParameters text state arguments).position "is" true}

def procedureDeclarationAt (text : Source) (state : ParserState) (arguments : Bool) : ParserState :=
  if procedureHeaderRejected text state arguments then invalidState else
  if (procedureHeaderParameters text state arguments).position = 0 then invalidState else
  if (procedureHeaderFrame text state arguments).position = 0 then invalidState else
    procedureBodyAt text state (procedureHeaderFrame text state arguments)
      (procedureNameFirst text state) (procedureNameAfter text state) arguments

end Silver.Compose
