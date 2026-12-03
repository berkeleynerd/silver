module

public import Silver.ScalarWorkerApplicationStatementSourceChecks
public import Silver.ScalarOutputConsumerSourceChecks

@[expose] public section

namespace Silver.ApplicationPackageBodies.OriginalStatements
open ScalarFunctions.Occurrence.Mixed

/-- The application basic reader delegates to Basic_Body with the current
catalogue. Statement and tail retain the recursive control flow, effects and
failure results. Routine_Frame uses the same checked tree as the completion prefix. -/
structure CheckedSource : Prop where
  implementation : Source.lex Source.outputProfileBody = some Source.outputBodyTokens
  basic : ScalarFunctions.Occurrence.Mixed.Basic.Checked Source.outputBodyTokens
  statement : ControlNative.Application.StatementSource.Checked Source.outputBodyTokens
  tail : ApplicationTail.Checked Source.outputBodyTokens
  frame : ApplicationPackageRoutineFrame.SourceChecks.Checked Source.outputBodyTokens

theorem checked_source : CheckedSource where
  implementation := Source.outputBodyTokens_correct
  basic := ScalarFunctions.Occurrence.Mixed.Basic.actual_checked
  statement := ControlNative.Application.StatementSource.actual_checked
  tail := ApplicationTail.actual_checked
  frame := ApplicationPackageRoutineFrame.SourceChecks.actual_checked

end Silver.ApplicationPackageBodies.OriginalStatements
