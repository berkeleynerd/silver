module

public import Silver.ScalarWorkerPhysical
public import Silver.ScalarWorkerPhysicalDispatch

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
open Compose ApplicationUnits ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageSourceBridge (WrapperStorage)
open ApplicationPackageSourceBridge.InterpretedSource (returnedValue returnedValue_eq)
open ScalarFunctions.Initializers MainPhysical.Application
open MainPhysical.WorkerScanner.PackageCompletion (ObjectStorage)
open StaticTasks.InspectNative (physicalStep)
open StaticTasks

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Both branches use the same source library and physical protected
declaration. They supply their own body entry frames. The scalar branch
invokes the ordinary completion on the full protected result, retaining
the original task declaration list across both completion calls. -/
def selected (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (lexical : StaticTasks.Native.Lexical.Library) : Calls (lib.context ambient storage) sources where
  declaration := (StaticTasks.InspectNative.Physical.selected lib ambient storage backing sources).declaration
  other := (StaticTasks.InspectNative.Physical.selected lib ambient storage backing sources).body
  signature s :=
    ⟨returnedValue (Signature lib.units storage s) ⟨s.spec.info, invalidState⟩,
      (returnedValue_eq _ _ _ (signature_iff lib.units lib.unitSource storage s)).symm⟩
  names s sig :=
    ⟨ScalarReader.Bridge.readDeclarations lexical (lib.units.unitPrefix sources .packageSpecification).bytes
      sig.val.header.position sig.val.info, by
        rewrite [← sig.property]
        exact (names_eq lib.units lib.unitSource s lexical).symm⟩
  body s outer guard started :=
    ⟨BodyFrame.Native.implementation.eval (physicalStep lib backing sources s.valid.1)
      (lib.units.unitPrefix sources .packageBody).bytes outer.globals outer.info,
      (body_eq lib ambient storage backing s guard started).symm⟩
  ordinary s outer result guard started closed :=
    ⟨(physicalStep lib backing sources s.valid.1).read (lib.units.unitPrefix sources .packageBody).bytes
      result.val.globals result.val.info,
      (ordinary_eq lib ambient storage backing s guard started result.property closed).symm⟩
  workers r ds :=
    ⟨ScalarReader.Bridge.readCompletions lexical (lib.units.unitPrefix sources .packageBody).bytes
      (valid_body lib.units lib.unitSource r.valid) r.completed.globals.position r.completed.info ds.val, by
        rewrite [← ds.property]
        exact (workers_eq lib.units lib.unitSource r.toStart lexical r.completed).symm⟩

def run (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) : Option (Admission.Result (lib.context ambient storage) sources) :=
  runWith (selected lib ambient storage backing sources StaticTasks.Native.Lexical.concrete) represented

/-- Without layout, acceptance or successful inspection premises, the
physical calls produce exactly the same empty or tagged return. -/
theorem run_eq (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) :
    run lib ambient storage backing sources represented =
      Admission.dispatch (lib.context ambient storage) sources represented :=
  runWith_eq (selected lib ambient storage backing sources StaticTasks.Native.Lexical.concrete) represented

end Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
