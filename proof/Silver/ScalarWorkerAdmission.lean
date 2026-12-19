module

public import Silver.StaticTaskInspectNative
public import Silver.ScalarWorkerReader
public import Silver.StaticTaskMain

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageNames
open ApplicationPackageDeclarations ApplicationPackageBodies ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Initializers MainPhysical.Application
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open StaticTasks ApplicationAdmission

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The first three declaration slots are protected. Parameter i belongs
to routine i+1, so the function argument is checked in the same scan. -/
def slot (text : Source) (info : Metadata) (i : Nat) : Bool :=
  let action := info.routineAt i
  let next := info.routineAt (i+1)
  let arg := info.parameterAt i
  decide (action.kind = .procedure) && (entryAt text action.specFirst == decide (i = 2)) &&
    decide (next.formalFirst = i) && decide (next.count = 1) &&
    decide (arg.mode = if i = 1 then .output else .input) &&
    decide (arg.kind = .integer) && decide (arg.typeIdentity = 1) && decide (arg.bounds = .full)

def signatures (text : Source) (info : Metadata) : Bool :=
  let compute := info.routineAt 4
  info.exports.isEmpty && decide (info.states.length = info.protectedStateCount) &&
    decide (info.protectedRoutineCount = 3) && decide (info.routines.length = 4) &&
    decide (info.parameters.length = 3) && decide ((info.routineAt 1).count = 0) &&
    [1,2,3].all (slot text info) && decide (compute.kind = .function) &&
    decide (compute.resultKind = .integer) && decide (compute.resultTypeIdentity = 1) &&
    decide (compute.resultBounds = .full)

def barrier (text : Source) (info : Metadata) :=
  barrierName text (tokenAfter text (info.parameterAt 1).bodyTypeName.after (.symbol ")"))

def cell (text : Source) (info : Metadata) :=
  lookupState (metadataText text) info (barrier text info)

/-- The out formal is already visible at the barrier. A same-named
component is hidden, regardless of how the two are capitalized. -/
def actions (text : Source) (info : Metadata) : Bool :=
  let arg := info.parameterAt 1
  let compute := info.routineAt 4
  let index := cell text info
  decide (info.completed = 4) &&
    decide (1 ≤ arg.bodyTypeName.after ∧ arg.bodyTypeName.after ≤ text.length) &&
    !entryAt text compute.bodyFirst &&
    decide (1 ≤ compute.bodyResultName.after ∧ compute.bodyResultName.after ≤ text.length) &&
    decide (tokenAfter text (tokenAfter text compute.bodyResultName.after (.word "is")) (.symbol "(") = 0) &&
    [1,2,3].all (fun i => entryAt text (info.routineAt i).bodyFirst == decide (i = 2)) &&
    decide (compute.mayRead = emptyStateSet) && decide (compute.mayWrite = emptyStateSet) &&
    decide (compute.directCallees = emptyRoutineSet) && !compute.acquiresProtected &&
    decide (compute.effectSummary = {}) && decide (1 ≤ index ∧ index ≤ info.protectedStateCount) &&
    decide ((info.stateAt index).kind = .boolean) &&
    !sameName (metadataText text) (barrier text info) arg.bodyName

variable {ctx : CurrentTools.Context} {sources : Bundle}

/-- State at the only dispatch site, immediately after Protected_Spec_At.
The partial frame and metadata have the original source offsets. -/
structure Start (ctx : CurrentTools.Context) (sources : Bundle) where
  valid : sources.Valid
  first : SpecificationState
  spec : ApplicationPackageDeclarations.SpecificationResult
  entered : specificationStart (modelSpecificationCalls ctx.booleans.condition)
    (sources.prefix .packageSpecification) {units := sources.units} = .loop first
  declared : Specification.read ctx.booleans.condition (sources.prefix .packageSpecification)
    first.exports first.info = spec
  present : spec.exports.position ≠ 0
  three : spec.info.protectedRoutineCount = 3

def Start.signature (s : Start ctx sources) : SignatureResult :=
  readSignature (sources.prefix .packageSpecification) s.spec.exports s.spec.info false

def Start.frame (s : Start ctx sources) : ParserState :=
  let name := (s.signature.info.routineAt 4).specName
  {s.spec.exports with
    position := s.signature.header.position
    «hiding» := hideName (sources.prefix .packageSpecification) s.spec.exports.hiding name.first name.after}

def Start.names (s : Start ctx sources) :=
  ScalarReader.declarations (sources.prefix .packageSpecification) s.frame.position s.signature.info

/-- No context-clause reader on this route. The first word at the body
boundary must already be package. -/
def plain (calls : UnitCalls) : UnitCalls := BodyContext.withContext BodyContext.plain calls

def Start.calls (s : Start ctx sources) :=
  PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength s.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary

def Start.unitCalls (s : Start ctx sources) :=
  plain (PackageReaders.unitCalls (.packed sources .packageBody) (bodyLength s.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)

def Start.step (s : Start ctx sources) :=
  Completion.step (MainPhysical.expression (.packed sources .packageBody)) s.calls

structure Reading (ctx : CurrentTools.Context) (sources : Bundle) extends Start ctx sources where
  outer : UnitState
  protectedBody : CompletionResult
  completed : CompletionResult
  active : ApplicationPackageFrames.stateValid (sources.prefix .packageSpecification) spec.exports = true
  functionWord : tokenAfter (sources.prefix .packageSpecification) spec.exports.position (.word "function") ≠ 0
  written : toStart.signature.header.position ≠ 0
  roles : signatures (sources.prefix .packageSpecification) toStart.signature.info = true
  named : validName (metadataText (sources.prefix .packageSpecification))
    (toStart.signature.info.routineAt 4).specName = true
  declarations : toStart.names ≠ []
  bodyState : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) toStart.frame = true
  started : startUnit toStart.unitCalls (sources.prefix .packageBody) toStart.frame toStart.signature.info =
    .continued outer
  validOuter : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) outer.globals = true
  read : BodyFrame.readBody toStart.step (sources.prefix .packageBody) outer.globals outer.info = protectedBody
  closed : protectedBody.globals.position ≠ 0
  ordinary : Completion.run (MainPhysical.expression (.packed sources .packageBody)) toStart.calls
    (sources.prefix .packageBody) protectedBody.globals protectedBody.info = completed
  done : completed.globals.position ≠ 0
  checked : actions (sources.prefix .packageBody) completed.info = true

def Reading.workers (r : Reading ctx sources) :=
  ScalarReader.completions (sources.prefix .packageBody) r.completed.globals.position
    r.completed.info r.toStart.names

def Reading.finalInfo (r : Reading ctx sources) := InspectNative.install sources r.completed.info

structure Inventory (ctx : CurrentTools.Context) (sources : Bundle) where
  original : Reading ctx sources
  present : original.workers ≠ []
  complete : completeMetadata (metadataText (sources.pool.take sources.used)) original.completed.info = true
  layout : original.finalInfo.units = sources.units
  main : hasMainDeclaration (metadataText (sources.pool.take sources.used)) original.finalInfo = true
  final : completeMetadata (metadataText (sources.pool.take sources.used)) original.finalInfo = true

def finish (r : Reading ctx sources) : Option (Inventory ctx sources) :=
  let text := metadataText (sources.pool.take sources.used)
  if present : r.workers = [] then none else
  if complete : completeMetadata text r.completed.info then
    if layout : unitsEqual r.finalInfo.units sources.units then
      if main : hasMainDeclaration text r.finalInfo then
        if final : completeMetadata text r.finalInfo then
          some ⟨r, present, complete, (unitsEqual_iff _ _).mp layout, main, final⟩
        else none
      else none
    else none
  else none

def inspectScalar (s : Start ctx sources) : Option (Inventory ctx sources) :=
  let text := sources.prefix .packageSpecification
  let impl := sources.prefix .packageBody
  if active : ApplicationPackageFrames.stateValid text s.spec.exports then
    if word : tokenAfter text s.spec.exports.position (.word "function") = 0 then none else
    if written : s.signature.header.position = 0 then none else
    if roles : signatures text s.signature.info then
      if named : validName (metadataText text) (s.signature.info.routineAt 4).specName then
        if declared : s.names = [] then none else
        if bodyState : ApplicationPackageFrames.stateValid impl s.frame then
          match started : startUnit s.unitCalls impl s.frame s.signature.info with
          | .returned _ => none
          | .continued outer =>
            if valid : ApplicationPackageFrames.stateValid impl outer.globals then
              let initial := BodyFrame.readBody s.step impl outer.globals outer.info
              if closed : initial.globals.position = 0 then none else
              let result := Completion.run (MainPhysical.expression (.packed sources .packageBody))
                s.calls impl initial.globals initial.info
              if done : result.globals.position = 0 then none else
              if checked : actions impl result.info then
                finish ⟨s, outer, initial, result, active, word, written, roles, named, declared,
                  bodyState, started, valid, rfl, closed, rfl, done, checked⟩
              else none
            else none
        else none
      else none
    else none
  else none

/-- The three-action branch returns directly even on failure. Other
applications use the original static or periodic reader, including all
its rejection paths. -/
abbrev Result (ctx : CurrentTools.Context) (sources : Bundle) :=
  Sum (StaticTasks.Inventory ctx sources) (Inventory ctx sources)

def dispatch (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable) :
    Option (Result ctx sources) := do
  if layout : sources.Layout then
    let input := sources.pool.take sources.used
    unless ctx.imports.allowedSource input do return ← none
    let _ ← ApplicationAdmission.chargeUnits (ctx.callbacks sources bounded) sources
      ApplicationAdmission.originalKinds maxConcatenations
    let text := sources.prefix .packageSpecification
    let reader := ctx.booleans.condition
    match entered : specificationStart (modelSpecificationCalls reader) text {units := sources.units} with
    | .returned _ => none
    | .loop first =>
      if !ApplicationPackageFrames.stateValid text first.exports then none else
      let spec := Specification.read reader text first.exports first.info
      if present : spec.exports.position = 0 then none else
      if three : spec.info.protectedRoutineCount = 3 then
        (inspectScalar ⟨⟨bounded, layout⟩, first, spec, entered, rfl, present, three⟩).map Sum.inr
      else
        let names := Reader.declarations text spec.exports.position spec.info
        if named : names = [] then none else
        let d : InspectNative.Declared ctx sources := ⟨⟨bounded, layout⟩, first, spec, entered, rfl, present, named⟩
        (InspectNative.completeWorkers d (fun p => InspectNative.finish p some)).map Sum.inl
  else none

theorem roles (a : Inventory ctx sources) :
    ScalarReader.Shape (sources.prefix .packageSpecification) a.original.toStart.signature.info
      a.original.toStart.names ∧
    ScalarReader.Complete (sources.prefix .packageBody) a.original.completed.globals.position
      a.original.completed.info a.original.toStart.names a.original.workers :=
  ⟨ScalarReader.declarations_shape a.original.declarations, ScalarReader.completions_sound a.present⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
