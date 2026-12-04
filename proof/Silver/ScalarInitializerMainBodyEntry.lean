module

public import Silver.ScalarInitializerMainSourceExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed MainWalk

/-- The executable body starts after the original begin token. The parser
retains its preceding declarations and the caller's accumulated effect flags. -/
def bodyEntry (file : OriginalFile) (result : State) (assigned output : Bool) : ScanResult :=
  ⟨{result.control with position := fixedAfter file.prefixBytes result.control.position "begin" true}, assigned, output⟩

theorem AtBegin.enter {file schema globals bits option library initial before result final rows checks inherited}
    {raw : Arguments.Runtime.Arguments} (valid : schema.Valid)
    (source : AtBegin (originalMain file schema globals bits option library) (sourceMainInputs schema option raw)
      initial before result final rows checks inherited) (assigned output : Bool) :
    let entry := bodyEntry file result assigned output
    entry.state.position ≠ 0 ∧ MainDispatch.Discharged checks ∧
      ∃ stores, executeDeclarations (sourceMainInputs schema option raw) before rows = some stores ∧
        (mainRuntime (sourceMainInputs schema option raw) stores).Fits (contextOf entry) localLayout schema
          ((contextOf entry).flow (bodyOf entry).facts) := by
  cases source.physical
  obtain ⟨checked, stores, ran, fitted⟩ := source.execution valid
  exact ⟨source.objects.beginToken, checked, stores, ran, fitted⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
