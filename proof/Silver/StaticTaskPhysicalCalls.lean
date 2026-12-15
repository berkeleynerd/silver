module

public import Silver.StaticTaskPhysicalUnit
public import Silver.ProtectedPhysicalComponents

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.InspectNative.Physical
open Compose ApplicationUnits ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageSourceBridge (WrapperStorage)
open ApplicationPackageSourceBridge.InterpretedSource (returnedValue returnedValue_eq)
open ScalarFunctions.Initializers.MainPhysical.Application
open ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion (ObjectStorage)
open ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
open CurrentTools (Context)

variable {ctx : Context} {sources : Bundle}

/-- Native output relation at the direct Protected_Spec_At call. The private
field reader uses the physical workers of this same source library. -/
def Declaration (lib : SourceLibraries) (storage : WrapperStorage) (backing : ObjectStorage)
    (prior : ApplicationNative.Locals) (sources : Bundle) (first : SpecificationState)
    (wanted : SpecificationResult) : Prop :=
  let reader := lib.readers.static.condition
  let worker := physicalObject lib.readers.physical.toPhysicalWorkers reader backing
  Specification.DeclarationNative.procedure.Exec
    (Specification.DeclarationNative.withObject reader worker)
    (Specification.DeclarationNative.procedures storage.procedures) storage.specificationBacking
    (Specification.DeclarationNative.arguments prior (sources.prefix .packageSpecification)
      first.exports first.info)
    (fun store => wanted = Specification.DeclarationNative.result store)

/-- The package header establishes the entire physical domain. Neither a
nonzero return nor a successful surrounding specification is needed. -/
theorem declaration_iff (lib : SourceLibraries) (storage : WrapperStorage) (backing : ObjectStorage)
    (prior : ApplicationNative.Locals) (valid : sources.Valid) {first}
    (entered : specificationStart (modelSpecificationCalls lib.readers.static.condition)
      (sources.prefix .packageSpecification) {units := sources.units} = .loop first)
    (wanted : SpecificationResult) :
    Declaration lib storage backing prior sources first wanted ↔
      wanted = Specification.read lib.readers.static.condition
        (sources.prefix .packageSpecification) first.exports first.info := by
  have calls := component_execution lib.readers.physical lib.readers.static valid storage backing
  exact calls.declaration prior first (calls.entry _ first entered) wanted

/-- Each callback returns the full in-out pair. Its equation is kept for
the typed continuation, which records the selected declaration and body. -/
structure Calls (ctx : Context) (sources : Bundle) where
  declaration : sources.Valid → ∀ first, specificationStart (modelSpecificationCalls ctx.booleans.condition)
    (sources.prefix .packageSpecification) {units := sources.units} = .loop first →
    {out : SpecificationResult // Specification.read ctx.booleans.condition
      (sources.prefix .packageSpecification) first.exports first.info = out}
  body : ∀ (d : Declared ctx sources) outer,
    ApplicationPackageFrames.stateValid (sources.prefix .packageBody) d.spec.exports = true →
    startUnit d.calls (sources.prefix .packageBody) d.spec.exports d.spec.info = .continued outer →
    {out : CompletionResult // BodyFrame.readBody d.modelStep
      (sources.prefix .packageBody) outer.globals outer.info = out}

/-- The declaration has relational native semantics. Existence and agreement
for every possible output both follow from the original procedure. The body
has a functional native interpreter, installed directly in the second slot. -/
def selected (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle) :
    Calls (lib.context ambient storage) sources where
  declaration valid first entered :=
    ⟨returnedValue (Declaration lib storage backing ambient sources first) ⟨first.info, first.exports⟩,
      (returnedValue_eq _ _ _ (declaration_iff lib storage backing ambient valid entered)).symm⟩
  body d outer guard started :=
    ⟨BodyFrame.Native.implementation.eval (physicalStep lib backing sources d.valid.1)
      (sources.prefix .packageBody) outer.globals outer.info,
      (physical_body lib ambient storage backing d guard started).symm⟩

private def reference (ctx : Context) (sources : Bundle) : Calls ctx sources where
  declaration _ _ _ := ⟨_, rfl⟩
  body _ _ _ _ := ⟨_, rfl⟩

private theorem same_calls (calls : Calls ctx sources) : calls = reference ctx sources := by
  cases calls with
  | mk declaration body =>
    unfold reference
    congr 1
    · funext valid first entered
      exact Subtype.ext (declaration valid first entered).property.symm
    · funext d outer guard started
      exact Subtype.ext (body d outer guard started).property.symm

/-- The two calls occur after their respective frame guards. Every early
return still precedes the next call, including a failed task declaration. -/
def runWith (calls : Calls ctx sources) (represented : sources.Representable) : Answer ctx sources :=
  charge ctx sources represented fun ok =>
    let text := sources.prefix .packageSpecification
    match entered : specificationStart (modelSpecificationCalls ctx.booleans.condition) text
        {units := sources.units} with
    | .returned _ => none
    | .loop first =>
      if !ApplicationPackageFrames.stateValid text first.exports then none else
      let spec := calls.declaration ok.down first entered
      if present : spec.val.exports.position = 0 then none else
      let names := Reader.declarations text spec.val.exports.position spec.val.info
      if named : names = [] then none else
      let d : Declared ctx sources := ⟨ok.down, first, spec.val, entered, spec.property, present, named⟩
      let impl := sources.prefix .packageBody
      let start := (sources.units .packageBody).first
      if guard : ApplicationPackageFrames.stateValid impl d.spec.exports then
        if (Names.readContext impl start).after != start then none else
        match started : startUnit d.calls impl d.spec.exports d.spec.info with
        | .returned _ => none
        | .continued outer =>
          if !ApplicationPackageFrames.stateValid impl outer.globals then none else
          let result := calls.body d outer guard started
          if closed : result.val.globals.position = 0 then none else
          finish ⟨d, outer, result.val, guard, started, result.property, closed⟩ some
      else none

def run (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) : Answer (lib.context ambient storage) sources :=
  runWith (selected lib ambient storage backing sources) represented

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- At the reference callbacks the continuation is exactly the source-checked
program. In particular all rejecting paths return the same empty inventory. -/
theorem run_native (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) :
    run lib ambient storage backing sources represented =
      InspectNative.run (lib.context ambient storage) sources represented := by
  unfold run
  rw [same_calls (selected lib ambient storage backing sources)] <;> rfl

theorem run_eq (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) :
    run lib ambient storage backing sources represented =
      inspect (lib.context ambient storage) sources represented :=
  (run_native lib ambient storage backing sources represented).trans (InspectNative.run_eq ..)

end Silver.Packages.ProtectedObjects.StaticTasks.InspectNative.Physical
end
