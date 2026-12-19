module

public import Silver.ScalarWorkerPhysicalReader

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
open Compose PackageBindings ApplicationUnits ApplicationPackageNames ApplicationPackageBodies
open ApplicationPackageDeclarations ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open MainPhysical.Application

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

variable {ctx : CurrentTools.Context} {sources : Bundle}

/-- Keep the actual return, including partial writes on every rejected
path. The attached equation transports only the facts needed to enter
the next call or certify a successful inventory. -/
abbrev Returned {α : Type} (model : α) := {value : α // model = value}

def staticStep (d : StaticTasks.InspectNative.Declared ctx sources) :=
  Completion.step (MainPhysical.expression (.packed sources .packageBody))
    (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength d.valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)

structure Calls (ctx : CurrentTools.Context) (sources : Bundle) where
  declaration : sources.Valid → ∀ first,
    specificationStart (modelSpecificationCalls ctx.booleans.condition)
      (sources.prefix .packageSpecification) {units := sources.units} = .loop first →
    Returned (Specification.read ctx.booleans.condition (sources.prefix .packageSpecification)
      first.exports first.info)
  other : ∀ (d : StaticTasks.InspectNative.Declared ctx sources) outer,
    ApplicationPackageFrames.stateValid (sources.prefix .packageBody) d.spec.exports = true →
    startUnit d.calls (sources.prefix .packageBody) d.spec.exports d.spec.info = .continued outer →
    Returned (BodyFrame.readBody (staticStep d) (sources.prefix .packageBody) outer.globals outer.info)
  signature : ∀ s : Admission.Start ctx sources, Returned s.signature
  names : ∀ s : Admission.Start ctx sources, Returned s.signature → Returned s.names
  body : ∀ (s : Admission.Start ctx sources) outer,
    ApplicationPackageFrames.stateValid (sources.prefix .packageBody) s.frame = true →
    startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info = .continued outer →
    Returned (BodyFrame.readBody s.step (sources.prefix .packageBody) outer.globals outer.info)
  ordinary : ∀ (s : Admission.Start ctx sources) (outer : UnitState)
    (result : Returned (BodyFrame.readBody s.step (sources.prefix .packageBody) outer.globals outer.info)),
    ApplicationPackageFrames.stateValid (sources.prefix .packageBody) s.frame = true →
    startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info = .continued outer →
    result.val.globals.position ≠ 0 →
    Returned (Completion.run (MainPhysical.expression (.packed sources .packageBody)) s.calls
      (sources.prefix .packageBody) result.val.globals result.val.info)
  workers : ∀ r : Admission.Reading ctx sources, Returned r.toStart.names → Returned r.workers

private def reference (ctx : CurrentTools.Context) (sources : Bundle) : Calls ctx sources where
  declaration _ _ _ := ⟨_,rfl⟩
  other _ _ _ _ := ⟨_,rfl⟩
  signature _ := ⟨_,rfl⟩
  names _ _ := ⟨_,rfl⟩
  body _ _ _ _ := ⟨_,rfl⟩
  ordinary _ _ _ _ _ _ := ⟨_,rfl⟩
  workers _ _ := ⟨_,rfl⟩

private theorem same_calls (c : Calls ctx sources) : c = reference ctx sources := by
  cases c with
  | mk declaration other signature names body ordinary workers =>
    unfold reference
    congr 1
    · funext valid first entered
      exact Subtype.ext (declaration valid first entered).property.symm
    · funext d outer guard started
      exact Subtype.ext (other d outer guard started).property.symm
    · funext s
      exact Subtype.ext (signature s).property.symm
    · funext s sig
      exact Subtype.ext (names s sig).property.symm
    · funext s outer guard started
      exact Subtype.ext (body s outer guard started).property.symm
    · funext s outer result guard started live
      exact Subtype.ext (ordinary s outer result guard started live).property.symm
    · funext r ds
      exact Subtype.ext (workers r ds).property.symm

def frameFor (s : Admission.Start ctx sources) (sig : SignatureResult) : ParserState :=
  let name := (sig.info.routineAt 4).specName
  {s.spec.exports with
    position := sig.header.position
    «hiding» := hideName (sources.prefix .packageSpecification) s.spec.exports.hiding name.first name.after}

def finishWith (r : Admission.Reading ctx sources) (workers : Returned r.workers) :
    Option (Admission.Inventory ctx sources) :=
  let text := metadataText (sources.pool.take sources.used)
  if present : workers.val = [] then none else
  if complete : completeMetadata text r.completed.info then
    if layout : ApplicationAdmission.unitsEqual r.finalInfo.units sources.units then
      if main : hasMainDeclaration text r.finalInfo then
        if final : completeMetadata text r.finalInfo then
          some ⟨r, fun empty => present (workers.property.symm.trans empty), complete,
            (ApplicationAdmission.unitsEqual_iff _ _).mp layout, main, final⟩
        else none
      else none
    else none
  else none

/-- Use the returned signature for the worker declarations, the public
body frame and its metadata, the protected output as the helper's input,
and the returned task list for the last nonempty test. -/
def scalarWith (c : Calls ctx sources) (s : Admission.Start ctx sources) :
    Option (Admission.Inventory ctx sources) :=
  let text := sources.prefix .packageSpecification
  let impl := sources.prefix .packageBody
  if active : ApplicationPackageFrames.stateValid text s.spec.exports then
    if word : tokenAfter text s.spec.exports.position (.word "function") = 0 then none else
    let sig := c.signature s
    if written : sig.val.header.position = 0 then none else
    if roles : Admission.signatures text sig.val.info then
      if named : validName (metadataText text) (sig.val.info.routineAt 4).specName then
        let ds := c.names s sig
        if declared : ds.val = [] then none else
        let frame := frameFor s sig.val
        if bodyState : ApplicationPackageFrames.stateValid impl frame then
          match started : startUnit s.unitCalls impl frame sig.val.info with
          | .returned _ => none
          | .continued outer =>
            if valid : ApplicationPackageFrames.stateValid impl outer.globals then
              have guard : ApplicationPackageFrames.stateValid impl s.frame = true := by
                change ApplicationPackageFrames.stateValid impl (frameFor s s.signature) = true
                rw [sig.property]
                exact bodyState
              have entered : startUnit s.unitCalls impl s.frame s.signature.info = .continued outer := by
                change startUnit s.unitCalls impl (frameFor s s.signature) s.signature.info = _
                rw [sig.property]
                exact started
              let initial := c.body s outer guard entered
              if closed : initial.val.globals.position = 0 then none else
              let result := c.ordinary s outer initial guard entered closed
              if done : result.val.globals.position = 0 then none else
              if checked : Admission.actions impl result.val.info then
                let r : Admission.Reading ctx sources := ⟨s, outer, initial.val, result.val,
                  active, word, by rw [sig.property]; exact written,
                  by rw [sig.property]; exact roles, by rw [sig.property]; exact named,
                  fun empty => declared (ds.property.symm.trans empty), guard, entered,
                  valid, initial.property, closed, result.property, done, checked⟩
                finishWith r (c.workers r ds)
              else none
            else none
        else none
      else none
    else none
  else none

def otherWith (c : Calls ctx sources) (d : StaticTasks.InspectNative.Declared ctx sources) :
    StaticTasks.InspectNative.Answer ctx sources :=
  let impl := sources.prefix .packageBody
  if guard : ApplicationPackageFrames.stateValid impl d.spec.exports then
    match started : startUnit d.calls impl d.spec.exports d.spec.info with
    | .returned _ => none
    | .continued outer =>
      if !ApplicationPackageFrames.stateValid impl outer.globals then none else
      let result := c.other d outer guard started
      if closed : result.val.globals.position = 0 then none else
      StaticTasks.InspectNative.finish ⟨d, outer, result.val, guard, started, result.property, closed⟩ some
  else none

/-- There is exactly one declaration call. Its count selects the branch,
including all early returns of the selected branch. -/
def runWith (c : Calls ctx sources) (bounded : sources.Representable) :
    Option (Admission.Result ctx sources) := do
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
      let spec := c.declaration ⟨bounded, layout⟩ first entered
      if present : spec.val.exports.position = 0 then none else
      if three : spec.val.info.protectedRoutineCount = 3 then
        (scalarWith c ⟨⟨bounded, layout⟩, first, spec.val, entered, spec.property, present, three⟩).map Sum.inr
      else
        let names := StaticTasks.Reader.declarations text spec.val.exports.position spec.val.info
        if named : names = [] then none else
        let d : StaticTasks.InspectNative.Declared ctx sources :=
          ⟨⟨bounded, layout⟩, first, spec.val, entered, spec.property, present, named⟩
        (otherWith c d).map Sum.inl
  else none

attribute [local irreducible] Admission.Start.signature Admission.Start.names
  ApplicationPackageFrames.stateValid Admission.signatures Admission.actions
  Completion.run startUnit tokenAfter BodyFrame.readBodyWith

set_option maxHeartbeats 500000

theorem finishWith_eq (r : Admission.Reading ctx sources) (workers : Returned r.workers) :
    finishWith r workers = Admission.finish r := by
  rewrite [show workers = ⟨r.workers, rfl⟩ from Subtype.ext workers.property.symm]
  rfl

private theorem frame_original (s : Admission.Start ctx sources) :
    frameFor s s.signature = s.frame := rfl

attribute [local irreducible] Admission.finish Admission.Start.frame

theorem scalarWith_eq (c : Calls ctx sources) (s : Admission.Start ctx sources) :
    scalarWith c s = Admission.inspectScalar s := by
  rewrite [same_calls c]
  simp only [scalarWith, reference, frame_original, finishWith_eq, Admission.inspectScalar] <;> rfl

theorem otherWith_eq (c : Calls ctx sources) (d : StaticTasks.InspectNative.Declared ctx sources) :
    otherWith c d = StaticTasks.InspectNative.completeWorkers d
      (fun p => StaticTasks.InspectNative.finish p some) := by
  rewrite [same_calls c]
  simp only [otherWith, reference, staticStep, StaticTasks.InspectNative.completeWorkers] <;> rfl

theorem runWith_eq (c : Calls ctx sources) (bounded : sources.Representable) :
    runWith c bounded = Admission.dispatch ctx sources bounded := by
  unfold runWith
  rewrite [show scalarWith c = Admission.inspectScalar from funext (scalarWith_eq c),
    show otherWith c = (fun d => StaticTasks.InspectNative.completeWorkers d
      (fun p => StaticTasks.InspectNative.finish p some)) from funext (otherWith_eq c), same_calls c]
  rfl

end Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
