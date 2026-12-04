module

public import Silver.ApplicationAdmissionPackageDomains
public import Silver.ApplicationPackageUnitHistoryDomains
public import Silver.ApplicationPackageSpecificationOriginalInventory
public import Silver.PackageMetadataSemantics

@[expose] public section

namespace Silver.ApplicationPackageInitializers
open Compose Compose.Expressions Predicate ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageObjectRows ApplicationPackageExportRows

/-- The original BodyHistory retains every raw state initializer. These
checks are distinct from the normalized initial cells used during execution. -/
theorem BodyHistory.state_inventory (library : ApplicationPackageCompletion.Library)
    (reader : BooleanElaboration.Native.Reader) {sources : ApplicationUnits.Bundle}
    {specification : SpecificationResult} {result : ApplicationAdmission.BodyResult}
    (history : BodyHistory reader
      (ApplicationPackageCompletion.LeafLibraries.model (library.calls reader)) sources specification result)
    (valid : ValidText (sources.prefix .packageBody))
    (framed : ReaderFrame (sources.prefix .packageBody) specification.exports)
    (typed : specification.info.Typed) :
    ∃ entries : List (StateObject × ObjectSyntax), entries.map Prod.fst = history.objects ∧
      (∀ entry ∈ entries, entry.2.SourceAt (sources.prefix .packageBody)
        entry.1.before.globals entry.1.before.info false entry.1.object) ∧
      Predicate.discharged (entries.flatMap (stateObjectObligations (sources.prefix .packageBody))) = true := by
  have initial := unit_start_domain reader _ valid specification.exports framed specification.info typed history.entered
  exact (state_objects_inventory valid initial.frame history.declarations (fun _ _ => rfl)).2

end Silver.ApplicationPackageInitializers
