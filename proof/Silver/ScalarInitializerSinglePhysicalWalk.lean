module

public import Silver.ScalarInitializerSinglePhysicalOperands
public import Silver.ScalarInitializerPhysicalHeaderWalk
public import Silver.ScalarInitializerSingleSelectedExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ConditionNative ConditionNative.Reached

theorem SelectedCompilation.physicalHeaders {budget text result} (selected : SelectedCompilation budget text result)
    (lib : PhysicalLibrary) : SelectedHeaderCalls lib.toPhysicalWorkers selected.main.declarations.path := by
  have legal := (acceptedForm selected.selection.accepted).1
  apply selected.main.declarations.path.physicalHeaders _ True.intro (fun _ _ _ => (by decide : (Integer.Interval.singleton 0).Bounded))
  intro option program cursor args stores frame ready fit typed
  exact singleHeaderReaders lib legal frame.valid ready.objects fit typed

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
