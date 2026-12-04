module

public import Silver.ScalarWorkerSingleSelectors
public import Silver.ScalarWorkerMainScanner
public import Silver.ScalarWorkerDeclarationSingle

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence.Mixed.ConditionNative.Reached

/-- The single-file compiler calls both workers on the same source. Each
form starts its declaration reader with the empty native initializer table. -/
noncomputable def singleFormCalls (w : PhysicalWorkers) : SingleForm.Calls where
  declarations := fun text state arguments =>
    (readDeclarations w (closedBody w) (.single text) ⟨state, emptyFacts.cells⟩ arguments {}).control
  statements := readStatements w

/-- The declaration equality is established at the chosen header. Its
positive result supplies the statement frame for every subsequent outcome. -/
theorem single_public_contracts (lib : PhysicalLibrary) (budget : Source → Bool) (text : Source)
    (result : Single.PublicResults) :
    Single.PublicContracts ((singleFormCalls lib.toPhysicalWorkers).outer budget) text result ↔
      Single.PublicContracts ((Single.physicalForms budget).bind budget) text result :=
  SingleForm.public_contracts (singleFormCalls lib.toPhysicalWorkers) budget text
    (fun form legal => ⟨Declaration.single_read lib legal form, read_statements lib legal form⟩) result

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
