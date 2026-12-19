module

public import Silver.ScalarWorkerInspectGuards
public import Silver.ApplicationPackageDeclarationsSignatureStates

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.InspectNative
open Compose PackageBindings ApplicationUnits ApplicationPackageDeclarations ApplicationPackageNames
open ApplicationPackageBodies ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Initializers MainPhysical.Application
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Admission

set_option maxRecDepth 100000
set_option maxHeartbeats 300000

variable {ctx : CurrentTools.Context} {sources : Bundle}

/-- The body boundary is taken directly from Sources. No task context
reader or declaration of ordinary objects precedes the protected body. -/
def plainBody (text : Source) (start : Nat) (frame : ParserState) (info : Metadata) : UnitStep :=
  let first := skipAt text (packageWord text (packageWord text start "package") "body")
  let last := nameAfter text first
  if !sameName (metadataText text) ⟨first, last⟩ ⟨info.nameFirst, info.nameAfter⟩ then
    .returned ⟨info, false⟩
  else
    let info := {info with ioLoaded := false, bodyNameFirst := first, bodyNameAfter := last}
    let frame := {frame with
      contextFirst := start
      position := sparkPragmaAfter text (tokenAfter text last (.word "is"))}
    if frame.position = 0 then .returned ⟨info, false⟩ else .continued ⟨frame, info, .objects⟩

private theorem first_units {calls : SpecificationCalls} {text units first}
    (entered : specificationStart calls text {units} = .loop first) :
    first.info.units = units := by
  dsimp only [specificationStart] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      rfl

theorem units (s : Start ctx sources) : s.signature.info.units = sources.units := by
  apply (readSignature_units (sources.prefix .packageSpecification) s.spec.exports s.spec.info false).trans
  rw [← s.declared]
  exact (Specification.read_post ..).1.trans (first_units s.entered)

private theorem first_body (reader : BooleanElaboration.Native.Reader)
    (completion : Source → ParserState → Metadata → CompletionResult)
    (text : Source) (frame : ParserState) (info : Metadata)
    (bound : (info.units .packageBody).first ≤ text.length + 1) :
    plainBody text (info.units .packageBody).first frame info =
      startUnit (plain (unitReaders reader completion)) text frame info := by
  simp only [plainBody, startUnit, plain, StaticTasks.BodyContext.withContext,
    StaticTasks.BodyContext.plain, unitReaders, bound, ↓reduceIte, Bool.false_or]

theorem plain_eq (s : Start ctx sources) :
    plainBody (sources.prefix .packageBody) (sources.units .packageBody).first s.frame s.signature.info =
      startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info := by
  rw [← units s]
  apply first_body ctx.booleans.condition (PackageReaders.completion (.packed sources .packageBody)
    (bodyLength s.valid.1) ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
  rw [units, sources.prefix_length s.valid]
  have := sources.span_bounds s.valid .packageBody
  omega

/-- The native guard results are used by the branch instructions. Their
equations transport only proofs of the guards into the inventory. -/
structure Calls (ctx : CurrentTools.Context) (sources : Bundle) where
  signature : ∀ text info, {answer : Bool // answer = signatures text info}
  entry : ∀ s : Start ctx sources, {result : UnitStep //
    result = startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info}
  actions : ∀ text info, {answer : Bool // answer = Admission.actions text info}

def native (ctx : CurrentTools.Context) (sources : Bundle) : Calls ctx sources where
  signature text info := ⟨signatureEval text info, signature_eq ..⟩
  entry s := ⟨_, plain_eq s⟩
  actions text info := ⟨actionEval text info, action_eq ..⟩

private def model (ctx : CurrentTools.Context) (sources : Bundle) : Calls ctx sources where
  signature _ _ := ⟨_, rfl⟩
  entry _ := ⟨_, rfl⟩
  actions _ _ := ⟨_, rfl⟩

private theorem calls_eq (c : Calls ctx sources) : c = model ctx sources := by
  cases c with
  | mk signature entry actions =>
    unfold model
    congr 1
    · funext text info
      exact Subtype.ext (signature text info).property
    · funext s
      exact Subtype.ext (entry s).property
    · funext text info
      exact Subtype.ext (actions text info).property

/-- Only the original declared function and two task names can be
passed across the two declare blocks. Retain the nonzero checks even on
paths where the preceding command already established them. -/
structure Prepared (ctx : CurrentTools.Context) (sources : Bundle) extends Start ctx sources where
  active : ApplicationPackageFrames.stateValid (sources.prefix .packageSpecification) spec.exports = true
  functionWord : tokenAfter (sources.prefix .packageSpecification) spec.exports.position (.word "function") ≠ 0
  written : toStart.signature.header.position ≠ 0
  roles : signatures (sources.prefix .packageSpecification) toStart.signature.info = true
  named : validName (metadataText (sources.prefix .packageSpecification))
    (toStart.signature.info.routineAt 4).specName = true
  declaredNames : toStart.names ≠ []

abbrev Answer (ctx : CurrentTools.Context) (sources : Bundle) := Option (Inventory ctx sources)

def prepare (c : Calls ctx sources) (s : Start ctx sources)
    (k : Prepared ctx sources → Answer ctx sources) : Answer ctx sources :=
  let text := sources.prefix .packageSpecification
  if active : ApplicationPackageFrames.stateValid text s.spec.exports then
    if s.spec.exports.position = 0 then none else
    if word : tokenAfter text s.spec.exports.position (.word "function") = 0 then none else
    if written : s.signature.header.position = 0 then none else
    let roles := c.signature text s.signature.info
    if accepted : roles.val then
      if named : validName (metadataText text) (s.signature.info.routineAt 4).specName then
        if declared : s.names = [] then none else
        k ⟨s, active, word, written, roles.property.symm.trans accepted, named, declared⟩
      else none
    else none
  else none

def complete (c : Calls ctx sources) (p : Prepared ctx sources)
    (k : Reading ctx sources → Answer ctx sources) : Answer ctx sources :=
  let s := p.toStart
  let impl := sources.prefix .packageBody
  if bodyState : ApplicationPackageFrames.stateValid impl s.frame then
    let selected := c.entry s
    match started : selected.val with
    | .returned _ => none
    | .continued outer =>
      if valid : ApplicationPackageFrames.stateValid impl outer.globals then
        let initial := BodyFrame.readBody s.step impl outer.globals outer.info
        if closed : initial.globals.position = 0 then none else
        let result := Completion.run (MainPhysical.expression (.packed sources .packageBody))
          s.calls impl initial.globals initial.info
        if done : result.globals.position = 0 then none else
        let action := c.actions impl result.info
        if checked : action.val then
          k ⟨s, outer, initial, result, p.active, p.functionWord, p.written, p.roles, p.named,
            p.declaredNames, bodyState, selected.property.symm.trans started, valid, rfl, closed,
            rfl, done, action.property.symm.trans checked⟩
        else none
      else none
  else none

inductive Phase | start | specification | body | inventory

def Store (ctx : CurrentTools.Context) (sources : Bundle) : Phase → Type
  | .start => Start ctx sources
  | .specification => Prepared ctx sources
  | .body => Reading ctx sources
  | .inventory => Inventory ctx sources

inductive Command : Phase → Phase → Type
  | declareWorkers : Command .start .specification
  | completeWorkers : Command .specification .body
  | finish : Command .body .inventory

def Command.exec (c : Calls ctx sources) : {i j : Phase} → Command i j →
    Store ctx sources i → (Store ctx sources j → Answer ctx sources) → Answer ctx sources
  | _, _, .declareWorkers, s, k => prepare c s k
  | _, _, .completeWorkers, p, k => complete c p k
  | _, _, .finish, r, k => (Admission.finish r).bind k

inductive Program : Phase → Type
  | done : Program .inventory
  | step {i j} (cmd : Command i j) (rest : Program j) : Program i

def Program.exec (c : Calls ctx sources) : {i : Phase} → Program i → Store ctx sources i → Answer ctx sources
  | _, .done, a => some a
  | _, .step op rest, input => op.exec c input (fun next => Program.exec c rest next)

def program : Program .start := .step .declareWorkers (.step .completeWorkers (.step .finish .done))

attribute [local irreducible] Admission.Start.signature Admission.Start.frame Admission.Start.names
  Admission.finish ApplicationPackageFrames.stateValid Admission.actions Admission.signatures
  Completion.run ApplicationPackageBodies.startUnit tokenAfter
theorem scalar_eq (s : Start ctx sources) :
    program.exec (native ctx sources) s = inspectScalar s := by
  rw [calls_eq (native ctx sources)]
  change prepare (model ctx sources) s
    (fun p => complete (model ctx sources) p (fun r => (Admission.finish r).bind some)) = _
  simp only [prepare, complete, model, inspectScalar, s.present, ↓reduceIte, Option.bind_fun_some] <;> rfl

/-- The alternate result type keeps both return paths observable. The
initial charge is unchanged by the type of its continuation. -/
def charge {α : Type} (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable)
    (k : PLift sources.Valid → Option α) : Option α := do
  if layout : sources.Layout then
    let input := sources.pool.take sources.used
    unless ctx.imports.allowedSource input do return ← none
    let _ ← ApplicationAdmission.chargeUnits (ctx.callbacks sources bounded) sources
      ApplicationAdmission.originalKinds maxConcatenations
    k ⟨⟨bounded, layout⟩⟩
  else none

theorem charge_static (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable)
    (k : PLift sources.Valid → StaticTasks.InspectNative.Answer ctx sources) :
    charge ctx sources bounded k = StaticTasks.InspectNative.charge ctx sources bounded k := rfl

/-- Both continuations receive the result of the very same Protected_Spec_At
call. A scalar rejection is an immediate return of No_Tasks. -/
def choose (ctx : CurrentTools.Context) (sources : Bundle) (ok : PLift sources.Valid)
    (scalar : Start ctx sources → Answer ctx sources)
    (other : StaticTasks.InspectNative.Declared ctx sources → StaticTasks.InspectNative.Answer ctx sources) :
    Option (Admission.Result ctx sources) :=
  let text := sources.prefix .packageSpecification
  let reader := ctx.booleans.condition
  match entered : specificationStart (modelSpecificationCalls reader) text {units := sources.units} with
  | .returned _ => none
  | .loop first =>
    if !ApplicationPackageFrames.stateValid text first.exports then none else
    let spec := Specification.read reader text first.exports first.info
    if present : spec.exports.position = 0 then none else
    if three : spec.info.protectedRoutineCount = 3 then
      (scalar ⟨ok.down, first, spec, entered, rfl, present, three⟩).map Sum.inr
    else
      let names := StaticTasks.Reader.declarations text spec.exports.position spec.info
      if named : names = [] then none else
      (other ⟨ok.down, first, spec, entered, rfl, present, named⟩).map Sum.inl

structure Selection where
  scalar : Program .start
  other : StaticTasks.InspectNative.Program .specification

def selection : Selection := ⟨program, .step .completeWorkers (.step .finish .done)⟩

def Selection.exec (d : Selection) (ctx : CurrentTools.Context) (sources : Bundle)
    (bounded : sources.Representable) : Option (Admission.Result ctx sources) :=
  charge ctx sources bounded fun ok =>
    choose ctx sources ok (d.scalar.exec (native ctx sources)) (d.other.exec ctx sources bounded)

theorem dispatch_eq (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable) :
    selection.exec ctx sources bounded = Admission.dispatch ctx sources bounded := by
  unfold Selection.exec selection
  rw [show program.exec (native ctx sources) = inspectScalar from funext scalar_eq] <;> rfl

end Silver.Packages.ProtectedObjects.ScalarWorkers.InspectNative
