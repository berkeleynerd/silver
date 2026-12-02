module

public import Silver.PredicateProcedureCallWholeSourceParts.ProcedureTargetActual
public import Silver.PredicateProcedureCallWholeSourceParts.ActualResult
public import Silver.PredicateProcedureCallWholeSourceParts.InvalidActual

@[expose] public section

namespace Silver.Predicate.ProcedureCallNative.SourceChecks
open Silver.SourceBridge

/-- Writable scalar and Boolean actuals still use the original exact target
reader. The current caller records its identity and rechecks sibling reads. -/
structure TargetChecked (tokens : List String) : Prop where
  trees : targetBody.wellFormed = true ∧ targetBody.scoped targetScope = true
  header : ∀ item ∈ headers.take 2, functionHeader item.1 item.2.1 tokens = some item.2.2
  body : ∀ item ∈ ordinary.take 1, Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction item.1 tokens = some item.2
  actualResult : Silver.Lexical.SourceBridge.recordDeclaration "procedure_actual_result" tokens =
    some ["record", "first", ",", "after", ":", "literal_position", ";", "scalar", ":", "scalar_expressions", ".", "binding_count", ";", "flag", ":", "boolean_count", ";", "end", "record"]
  invalidActual : Source.declaration "invalid_procedure_actual" tokens =
    some ["constant", "procedure_actual_result", ":=", "(", "0", ",", "0", ",", "0", ",", "0", ")"]

end Silver.Predicate.ProcedureCallNative.SourceChecks

namespace Silver.PredicateProcedureCallWholeSourceCandidate
open Silver.Predicate.ProcedureCallNative

theorem checked : SourceChecks.TargetChecked Output.SourceShape.outputImplementation where
  trees := ⟨checked_trees.1, checked_trees.2.1⟩
  header := by
    intro item member
    change item ∈ [_, _] at member
    rcases List.mem_cons.mp member with rfl | rest
    · exact Parts.headers_0
    · rcases List.mem_cons.mp rest with rfl | absent
      · exact Parts.headers_1
      · cases absent
  body := by
    intro item member
    change item ∈ [_] at member
    rcases List.mem_cons.mp member with rfl | absent
    · exact Parts.ordinary_0
    · cases absent
  actualResult := Parts.actualResult
  invalidActual := Parts.invalidActual

end Silver.PredicateProcedureCallWholeSourceCandidate
