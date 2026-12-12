module

public import Silver.ApplicationPackageCurrentBodiesSource
public import Silver.ScalarExpressionFunctionPackagePrefixNative

@[expose] public section

namespace Silver.ApplicationPackageBodies.SourceChecks
open ScalarFunctions.ExpressionFunctions ScalarFunctions.Initializers

/-- The unit, both completion arms and the catalogue-aware object reader share
the certified Output_Profile stream. Completion preserves signature writes on
rejection. Object evaluation returns the declared invalid result on failure. -/
structure CheckedSource : Prop where
  implementation : Source.lex Source.outputProfileBody = some Source.outputBodyTokens
  bodies : Current.Checked Source.outputBodyTokens
  completionExecution : ∀ (expression : PackageNative.RunExpression) (routines : PackageNative.OrdinaryCalls)
    (locals : ApplicationNative.Locals) (fuel : Nat),
    let calls := PackageNative.prefixCalls routines.primitives
    let initial := ApplicationPackageCompletion.Native.initializedLocals calls locals
    ((ApplicationPackageCompletion.Native.prefixCommands.eval
      (ApplicationPackageCompletion.Native.modelFunctions calls) (ApplicationPackageCompletion.Native.modelProcedures calls)
        fuel initial).map (PackageNative.afterPrefix expression routines)) =
      some (PackageNative.dispatch (locals .source "text") (locals .state "globals") (locals .metadata "info")
        expression (PackageNative.ordinaryBody routines))
  objectExecution : ∀ calls text frame info localObject catalog protectedComponent,
    PackageObjectNative.run calls text frame info localObject catalog protectedComponent =
      ((PackageObjectNative.parsed calls (PackageObjectNative.initial calls text frame info localObject catalog protectedComponent)).map
        (PackageObjectNative.finish calls)).getD {}

theorem checked_source : CheckedSource where
  implementation := Source.outputBodyTokens_correct
  bodies := Current.actual_checked
  completionExecution expression routines locals fuel :=
    (PackageNative.original_prefix expression routines locals fuel).trans
      (congrArg some (PackageNative.run_dispatch expression routines
        (locals .source "text") (locals .state "globals") (locals .metadata "info")))
  objectExecution calls text frame info localObject catalog protectedComponent :=
    PackageObjectNative.run_eq calls text frame info localObject catalog protectedComponent

end Silver.ApplicationPackageBodies.SourceChecks
