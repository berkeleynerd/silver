module

public import Silver.PredicateSourceRequirements
public import Silver.ScalarWorkerOrdinaryLoopSourceChecks
public import Silver.OutputSourceBridge

@[expose] public section

namespace Silver.Predicate.SourceChecks.LoopSourceParts

private theorem reviewed_body : Silver.Source.outputBodyTokens = SourceShape.bodyTokens :=
  Output.SourceBridge.actual_complete_shape.2.1

/-- The current loop tree carries counted-bound effects and both body masks;
its full body is selected from the same authoritative token stream. -/
theorem loop_body : ordinaryFunction "loop_body" SourceShape.bodyTokens =
    some (ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.LoopSource.render
      ScalarFunctions.Occurrence.Mixed.ControlNative.Loop.Program.body) := by
  rw [← reviewed_body]
  exact ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.LoopSource.actual_checked.body

end Silver.Predicate.SourceChecks.LoopSourceParts
