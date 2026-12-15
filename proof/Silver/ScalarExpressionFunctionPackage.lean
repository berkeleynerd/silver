module

public import Silver.ScalarExpressionFunctionSource
public import Silver.ScalarCallReadEffects
public import Silver.ApplicationPackageCompletionResult
public import Silver.ApplicationPackageCompletionSourceLayout

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence Compose Predicate Packages
open ApplicationPackageDeclarations ApplicationPackageFormalStorage

/-- Signature completion writes the body-name fields on the original
specification entry. Routine_Frame starts at the end of that checked header. -/
structure PackageHeader where
  index : Nat
  signature : SignatureResult
  frame : ParserState

def packageHeader (text : Source) (globals : ParserState) (info : PackageBindings.Metadata) : PackageHeader :=
  let index := info.completed + 1
  let signature := readSignature text globals info true
  ⟨index, signature, ApplicationPackageRoutineFrame.routineFrame ApplicationPackageBodies.routineFrameReaders
    text globals signature.info index signature.header.position⟩

def PackageHeader.item (h : PackageHeader) : PackageBindings.Routine := h.signature.info.routineAt h.index

def PackageHeader.inAction (h : PackageHeader) : Bool := decide (h.index ≤ h.signature.info.protectedRoutineCount)

def PackageHeader.allowsEffects (h : PackageHeader) : Bool := decide (h.item.kind = .procedure) && !h.inAction

def PackageHeader.catalog (h : PackageHeader) : Visibility.Catalog :=
  ⟨if h.inAction then .protectedAction else .packageRoutine, {}, h.signature.info, h.frame.subtypeNames,
    (ApplicationPackageBodies.formalIndices h.item).map (fun i => (h.signature.info.parameterAt i).bodyName),
    !h.inAction && decide (h.item.kind = .procedure)⟩

def PackageHeader.context (h : PackageHeader) : ParseContext :=
  {contextOf ⟨h.frame, false, false⟩ with declarationCount := 0}

def PackageHeader.Eligible (text : Source) (info : PackageBindings.Metadata) (h : PackageHeader) : Prop :=
  info.completed < info.routines.length ∧ h.signature.header.position ≠ 0 ∧
    ApplicationPackageBodies.formalRangeRejected h.signature.info h.item = false ∧ h.frame.position ≠ 0 ∧
    h.item.kind = .function ∧ fixedAfter text h.frame.position "(" false ≠ 0

instance (text info h) : Decidable (PackageHeader.Eligible text info h) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem packageHeader_source {text globals info}
    (eligible : (packageHeader text globals info).Eligible text info) :
    let h := packageHeader text globals info
    CompletedSignatureOrder text globals.position h.index h.signature ∧
      HeaderWindow globals.position h.signature.header.position
        ((ApplicationPackageBodies.formalIndices h.item).map h.signature.info.parameterAt) ∧
      h.frame.position = h.signature.header.position ∧ h.signature.info.states = info.states := by
  let h := packageHeader text globals info
  have order := readSignature_completed_order text globals info eligible.2.1
  have assigned : ApplicationPackageRoutineFrame.routineFrame ApplicationPackageBodies.routineFrameReaders
      text globals h.signature.info h.index h.signature.header.position = h.frame := rfl
  obtain ⟨hidden, retained, stored⟩ := routineFrame_tables
    (calls := ApplicationPackageBodies.routineFrameReaders) rfl rfl assigned eligible.2.2.2.1
  exact ⟨order, HeaderWindow.of_offsets order.progress order.formals.span order.formals.before,
    stored.position.trans retained.position, readSignature_states text globals info true⟩

def readPackage (file : OriginalFile) (grammars : ParseContext → Visibility.Catalog → Readers file.prefixBytes)
    (globals : ParserState) (info : PackageBindings.Metadata) (prior : Prefix) : Option CheckedBody := do
  let h := packageHeader file.prefixBytes globals info
  if h.Eligible file.prefixBytes info then
    let body ← readBody (grammars h.context h.catalog) (callerAt h.context)
      (prior.bodies (initialState h.signature.info.stateSchema)) h.frame.position (initialFlow h.context)
      h.item.resultDomain
    if globals.position < body.after then some body else none
  else none

/-- This includes a zero-formal function. Its body starts in the original
file after the matched completion header, with the complete signature mask. -/
theorem readPackage_source {file : OriginalFile} {grammars globals info prior body}
    (started : file.first ≤ globals.position)
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (read : readPackage file grammars globals info prior = some body) :
    let h := packageHeader file.prefixBytes globals info
    h.Eligible file.prefixBytes info ∧ globals.position < body.after ∧
    ∃ start close, BodyAt (grammars h.context h.catalog) (callerAt h.context) h.frame.position body start close ∧
      file.first ≤ start ∧ start ≤ file.prefixBytes.length + 1 ∧
      readResult (grammars h.context h.catalog) (callerAt h.context)
        (prior.bodies (initialState h.signature.info.stateSchema)) start (initialFlow h.context) h.item.resultDomain =
        some body.result := by
  let h := packageHeader file.prefixBytes globals info
  dsimp only [readPackage] at read
  split at read
  · rename_i eligible
    obtain ⟨parsed, operand, finish⟩ := Option.bind_eq_some_iff.mp read
    split at finish
    · rename_i advanced
      have equal : parsed = body := Option.some.inj finish
      subst body
      obtain ⟨order, _, cursor, _⟩ := packageHeader_source eligible
      have first : file.first ≤ h.frame.position := by
        rw [cursor]
        exact Nat.le_trans started (Nat.le_of_lt order.progress)
      have bound : h.frame.position ≤ file.prefixBytes.length + 1 := by rw [cursor]; exact order.bounded
      exact ⟨eligible, advanced, readBody_source first bound grammatical operand⟩
    · contradiction
  · contradiction

theorem readPackage_evaluate {file : OriginalFile} {grammars globals info prior body}
    (started : file.first ≤ globals.position)
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (read : readPackage file grammars globals info prior = some body)
    (valid : prior.Valid (packageHeader file.prefixBytes globals info).signature.info.stateSchema)
    {frame state} (fit : (packageHeader file.prefixBytes globals info).signature.info.stateSchema.Fits frame)
    (allows : let ctx := (packageHeader file.prefixBytes globals info).context
      (callerAt ctx).Allows (initialFlow ctx) state) :
    let h := packageHeader file.prefixBytes globals info
    ∃ value, body.result.evaluate (callerAt h.context) (prior.bodies frame) state = some value ∧
      h.item.resultDomain.Contains value := by
  obtain ⟨_, _, start, _, _, first, bound, operand⟩ := readPackage_source started grammatical read
  exact (readResult_sound first bound grammatical (prior.bodies_declarations _ frame)
    (fun _ _ found _ => (Prefix.ready valid).sound fit found _) operand allows).2

def PackageHeader.valueSignature (h : PackageHeader) : Signature :=
  ⟨(h.item.formals h.signature.info).map PackageBindings.Formal.domain, h.item.resultDomain⟩

def PackageHeader.layout (h : PackageHeader) (file : OriginalFile) : FrameLayout :=
  ApplicationPackageFrameLayout.layout file.prefixBytes.length h.signature.info h.context

/-- An expression body uses Ordinary_Input with no watched object. Its
package effect includes the original operand and every nested actual. -/
def PackageHeader.bodyReads (h : PackageHeader) (body : CheckedBody) : ScalarReadEffects.ReadEffect :=
  let value := body.result.originalInput.value
  ReadEffects.complete ⟨h.context, h.catalog, none⟩ value.term value.nested

/-- Bind the passed values and load the specification constants into fresh
locals. Private cells and all earlier package calls use the reached globals
of this invocation. -/
def PackageHeader.function (h : PackageHeader) (file : OriginalFile) (prior : Prefix) (body : CheckedBody)
    (inputs : List InputBinding) (specification : List LocalInitializer) : PackageFunction where
  firstFormal := h.item.formalFirst
  signature := h.valueSignature
  reads := h.signature.info.effectCells (h.bodyReads body).stateReads
  run globals values := do
    let bound := bindInputs Initializers.emptyFrame inputs values
    let state ← checkedInitializeLocals ⟨globals, bound⟩ specification
    body.result.evaluate (callerAt h.context) (prior.bodies globals) (scalarState (state.view (h.layout file)))

theorem packageFunction_sound {file : OriginalFile} {grammars globals info prior body}
    (started : file.first ≤ globals.position)
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (read : readPackage file grammars globals info prior = some body)
    (valid : prior.Valid (packageHeader file.prefixBytes globals info).signature.info.stateSchema)
    {inputs : List InputBinding} {seeds : List LocalInitializer} {seeded : SharedRanges}
    (schemaValid : (packageHeader file.prefixBytes globals info).signature.info.stateSchema.Valid)
    (bindingsValid : ∀ b ∈ inputs, b.Valid)
    (domains : inputs.map InputBinding.domain = (packageHeader file.prefixBytes globals info).valueSignature.formals)
    (load : let h := packageHeader file.prefixBytes globals info
      checkInitializers ⟨h.signature.info.stateSchema.integerRanges, inputRangesFrom Integer.emptyRanges inputs⟩
        seeds = some seeded)
    (readable : ∀ seed ∈ seeds, seed.Readable)
    (names : (packageHeader file.prefixBytes globals info).context.names.shape = Bindings.emptyShape)
    (entry : let h := packageHeader file.prefixBytes globals info
      initialFlow h.context = ⟨entryContext, seeded.view (h.layout file)⟩)
    {frame} (fits : (packageHeader file.prefixBytes globals info).signature.info.stateSchema.Fits frame)
    (allowed : State → Prop) :
    (((packageHeader file.prefixBytes globals info).function file prior body inputs seeds).atFrame frame).Sound allowed := by
  let h := packageHeader file.prefixBytes globals info
  intro _ _ values fit
  have actuals : ArgumentsFit (inputs.map InputBinding.domain) values := domains.symm ▸ fit
  have bound := invocation_inputs_full_domain schemaValid fits bindingsValid actuals
  obtain ⟨_, ranges, evaluated⟩ := checkInitializers_sound load readable bound
  let state := initializeLocals (⟨frame, bindInputs Initializers.emptyFrame inputs values⟩ : SharedState) seeds
  have entered : checkedInitializeLocals ⟨frame, bindInputs Initializers.emptyFrame inputs values⟩ seeds =
      some state := evaluated
  have bodyFit : (callerAt h.context).Allows (initialFlow h.context) (scalarState (state.view (h.layout file))) := by
    rw [entry]
    refine ⟨trivial, ?_, false, entryContext_allows false, SharedRanges.view_fits (state := state) ranges _⟩
    change Bindings.Fits h.context.names.shape [] Bindings.emptyValues
    rw [names]
    exact Bindings.empty_fits []
  obtain ⟨value, executed, correct⟩ := readPackage_evaluate started grammatical read valid fits bodyFit
  refine ⟨value, ?_, correct⟩
  change ((checkedInitializeLocals ⟨frame, bindInputs Initializers.emptyFrame inputs values⟩ seeds).bind _) = _
  rw [entered]
  exact executed

/-- The expression completion has no statement or output-initializer phase.
The native operand supplies the state-read mask written at this routine slot. -/
def PackageHeader.finishedItem (h : PackageHeader) (following : Nat) (reads : ScalarReadEffects.ReadEffect) :
    PackageBindings.Routine :=
  {h.item with
    bodyAfter := following
    mayRead := reads.stateReads
    directCallees := reads.directCallees
    mayWrite := PackageBindings.emptyStateSet
    assigned := false}

def PackageHeader.finish (h : PackageHeader) (globals : ParserState) (following : Nat)
    (reads : ScalarReadEffects.ReadEffect) : ApplicationPackageBodies.CompletionResult :=
  ⟨{globals with position := following},
    ApplicationPackageBodies.finishedInfo h.signature.info h.index (h.finishedItem following reads)⟩

theorem finish_package_fields {text globals info} (eligible : (packageHeader text globals info).Eligible text info)
    (following : Nat) (reads : ScalarReadEffects.ReadEffect) :
    let h := packageHeader text globals info
    let out := h.finish globals following reads
    out.globals = {globals with position := following} ∧ out.info.completed = info.completed + 1 ∧
      out.info.assigned = h.signature.info.assigned ∧
      out.info.routineAt (info.completed + 1) = h.finishedItem following reads ∧
      CompletedTables info out.info := by
  let h := packageHeader text globals info
  have signed : CompletedTables info h.signature.info := readSignature_tables text globals info
  have within : info.completed < h.signature.info.routines.length := by rw [signed.lengths.2]; exact eligible.1
  let item := h.finishedItem following reads
  have unchanged : routineDeclaration item = routineDeclaration h.item := rfl
  have preserved := SignatureTables.map_set_same routineDeclaration h.signature.info.routines
    (h.index - 1) item {} unchanged
  refine ⟨rfl, rfl, Bool.or_false _, ?_, ⟨⟨signed.declared, signed.outside⟩, preserved.trans signed.routineDeclarations, ?_⟩⟩
  · change (h.signature.info.routines.set (info.completed + 1 - 1) item).getD (info.completed + 1 - 1) {} = item
    simp only [Nat.add_one_sub_one, List.getD_eq_getElem?_getD, List.getElem?_set_self within, Option.getD_some]
  · intro i different
    change (h.signature.info.routines.set (info.completed + 1 - 1) item)[i]? = info.routines[i]?
    rw [Nat.add_one_sub_one, List.getElem?_set_ne different.symm, signed.otherRoutines i different]

def readPackageCompletion (file : OriginalFile)
    (grammars : ParseContext → Visibility.Catalog → Readers file.prefixBytes)
    (globals : ParserState) (info : PackageBindings.Metadata) (prior : Prefix) :
    Option ApplicationPackageBodies.CompletionResult :=
  let h := packageHeader file.prefixBytes globals info
  (readPackage file grammars globals info prior).map fun body =>
    h.finish globals body.after (h.bodyReads body)

/-- The original punctuation and nested call sites determine the completed
routine's source extent and the operand used to compute its stored mask. -/
theorem readPackageCompletion_source {file : OriginalFile} {grammars globals info prior out}
    (started : file.first ≤ globals.position)
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (completed : readPackageCompletion file grammars globals info prior = some out) :
    let h := packageHeader file.prefixBytes globals info
    ∃ body start close,
      readPackage file grammars globals info prior = some body ∧
      BodyAt (grammars h.context h.catalog) (callerAt h.context) h.frame.position body start close ∧
      PayloadFacts file (callerAt h.context) start body.result.originalInput ∧
      globals.position < body.after ∧ out.globals = {globals with position := body.after} ∧
      out.info.completed = info.completed + 1 ∧
      out.info.routineAt (info.completed + 1) = h.finishedItem body.after (h.bodyReads body) ∧
      CompletedTables info out.info := by
  obtain ⟨body, parsed, rfl⟩ := Option.map_eq_some_iff.mp completed
  obtain ⟨eligible, advanced, start, close, source, _, _, _⟩ := readPackage_source started grammatical parsed
  have fields := finish_package_fields eligible body.after
    ((packageHeader file.prefixBytes globals info).bodyReads body)
  exact ⟨body, start, close, parsed, source, Result.payloadFacts source.operand, advanced, fields.1,
    fields.2.1, fields.2.2.2.1, fields.2.2.2.2⟩

def Prefix.appendRoutine (prior : Prefix) (routine : Option PackageFunction) : Prefix :=
  {prior with routines := prior.routines ++ [routine]}

theorem Prefix.appendRoutine_valid {prior : Prefix} {schema : StateSchema} {routine : Option PackageFunction}
    (valid : prior.Valid schema)
    (checked : ∀ f, routine = some f → ∀ frame, schema.Fits frame → ∀ allowed, (f.atFrame frame).Sound allowed)
    (locality : ∀ f, routine = some f → f.LocalOn schema) : (prior.appendRoutine routine).Valid schema := by
  refine ⟨valid.localBodies, ?_, valid.localIndependent, ?_⟩
  · intro f member
    rcases List.mem_append.mp member with earlier | last
    · exact valid.packageBodies f earlier
    · exact checked f (List.mem_singleton.mp last).symm
  · intro f member
    rcases List.mem_append.mp member with earlier | last
    · exact valid.packageLocalOn f earlier
    · exact locality f (List.mem_singleton.mp last).symm

theorem Prefix.appendRoutine_new (prior : Prefix) (routine : Option PackageFunction) (frame : Frame) :
    (prior.appendRoutine routine).bodies frame (.packageFunction (prior.routines.length + 1)) =
      routine.map (·.atFrame frame) := by simp [appendRoutine, bodies]

theorem Prefix.appendRoutine_earlier {prior : Prefix} (routine : Option PackageFunction) (frame : Frame)
    {id : Nat} (existing : id ≤ prior.routines.length) :
    (prior.appendRoutine routine).bodies frame (.packageFunction id) = prior.bodies frame (.packageFunction id) := by
  cases id with
  | zero => rfl
  | succ i =>
    change (((prior.routines ++ [routine])[i]?).join.map _) = (prior.routines[i]?).join.map _
    rw [List.getElem?_append_left (show i < prior.routines.length by omega)]

end Silver.ScalarFunctions.ExpressionFunctions
