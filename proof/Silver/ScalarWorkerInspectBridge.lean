module

public import Silver.ScalarWorkerInspectProjection
public import Silver.ScalarWorkerInspectRender
public import Silver.ScalarWorkerReaderBridge

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.InspectNative
open Compose ApplicationUnits ApplicationPackageDeclarations
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open StaticTasks

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Each task suffix uses the corresponding prefix of the original packed
units. Neither the guard equations nor the dispatch equation require the
source bundle to pass any part of the reader. -/
structure Meaning (ctx : Context) (sources : Bundle) (bounded : sources.Representable) : Prop where
  library : StaticTasks.Native.Lexical.Checked
  guards : ∀ text info, signatureEval text info = Admission.signatures text info ∧
    actionEval text info = Admission.actions text info
  bodyEntry : ∀ s : Admission.Start ctx sources,
    plainBody (sources.prefix .packageBody) (sources.units .packageBody).first s.frame s.signature.info =
      ApplicationPackageBodies.startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info
  scalar : ∀ s : Admission.Start ctx sources,
    selection.scalar.exec (native ctx sources) s = Admission.inspectScalar s
  declarations : ∀ (c : StaticTasks.Native.Lexical.Library) (s : Admission.Start ctx sources),
    ScalarReader.Bridge.readDeclarations c (sources.prefix .packageSpecification)
      s.frame.position s.signature.info = s.names
  completions : ∀ (c : StaticTasks.Native.Lexical.Library) (r : Admission.Reading ctx sources),
    ScalarReader.Bridge.readCompletions c (sources.prefix .packageBody)
      (specification_prefix_valid sources r.valid .packageBody)
      r.completed.globals.position r.completed.info r.toStart.names = r.workers
  static : ∀ a : StaticTasks.Inventory ctx sources,
    Admission.dispatch ctx sources bounded = some (.inl a) ↔ StaticTasks.inspect ctx sources bounded = some a
  dispatcher : selection.exec ctx sources bounded = Admission.dispatch ctx sources bounded

theorem interpreted (ctx : Context) (sources : Bundle) (bounded : sources.Representable) :
    Meaning ctx sources bounded where
  library := StaticTasks.Native.Lexical.checked
  guards _ _ := ⟨signature_eq .., action_eq ..⟩
  bodyEntry := plain_eq
  scalar := scalar_eq
  declarations c s := ScalarReader.Bridge.declarations_eq c
    (specification_prefix_valid sources s.valid .packageSpecification) _ _
  completions c r := ScalarReader.Bridge.completions_eq c
    (specification_prefix_valid sources r.valid .packageBody) _ _ _
  static := dispatch_static bounded
  dispatcher := dispatch_eq ..

end Silver.Packages.ProtectedObjects.ScalarWorkers.InspectNative
