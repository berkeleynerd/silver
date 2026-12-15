module

public import Silver.ScalarExpressionFunctionPackageNativeSource
public import Silver.ApplicationPackageCompletionPrefix

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Occurrence Occurrence.Mixed SourceBridge ApplicationPackages
open ApplicationNative ApplicationPackageProcedure ApplicationPackageBodies ApplicationPackageDeclarations

/-- The signature update and routine-frame reader are the two native calls in
the reused prefix. Both receive the original global state and metadata. -/
def prefixCalls (primitives : CompletionCalls) : CompletionCalls :=
  {primitives with signatureAt := readSignature, routineFrame := ApplicationPackageRoutineFrame.routineFrame routineFrameReaders}

/-- Interpret the declared Package_Catalog value passed unaltered to both arms. -/
def sourceBranch (expression : RunExpression) (routines : OrdinaryCalls) (text : Source) (globals : ParserState)
    (h : PackageHeader) : Option ArmResult :=
  let catalog := RoutineCatalogNative.packageCatalogAt h.frame h.signature.info h.item h.inAction
  if selected text h then expressionResult globals (expression text h.context h.frame.position (mark h) catalog)
  else ordinaryBody routines text globals h catalog

theorem sourceBranch_eval (expression : RunExpression) (routines : OrdinaryCalls) (text : Source)
    (globals : ParserState) (h : PackageHeader) :
    sourceBranch expression routines text globals h = implementation.eval expression routines text globals h := by
  simp only [sourceBranch, RoutineCatalogNative.package_header, implementation, Choice.eval]
  split <;> rfl

def afterPrefix (expression : RunExpression) (routines : OrdinaryCalls) (out : Outcome) : CompletionResult :=
  let locals := out.locals
  let before := locals .state "globals"
  let info := locals .metadata "info"
  if out.returned then ⟨before, info⟩ else
    let h : PackageHeader := ⟨locals .number "index", ⟨info, locals .state "header"⟩, locals .state "frame"⟩
    let original := {before with position := locals .number "original"}
    complete h before (sourceBranch expression routines (locals .source "text") original h)

set_option backward.dsimp.instances true

private theorem after_prefix (expression : RunExpression) (routines : OrdinaryCalls) (locals : Locals)
    (entry : locals .number "original" = (locals .state "globals").position) :
    afterPrefix expression routines (ApplicationPackageCompletion.Native.prefixStep (prefixCalls routines.primitives) locals) =
      run expression routines (locals .source "text") (locals .state "globals") (locals .metadata "info") := by
  let text := locals .source "text"
  let globals := locals .state "globals"
  let info := locals .metadata "info"
  let h := packageHeader text globals info
  by_cases full : info.completed ≥ info.routines.length
  · simp only [info] at full
    simp +instances [ApplicationPackageCompletion.Native.prefixStep, full, run, afterPrefix,
      ApplicationPackageCompletion.Native.failed, completionFailed, Locals.set]
  · by_cases missing : h.signature.header.position = 0
    · simp +zetaDelta only [packageHeader] at full missing
      simp +instances [ApplicationPackageCompletion.Native.prefixStep, full, missing, run, packageHeader, prefixCalls,
        afterPrefix, ApplicationPackageCompletion.Native.failed, completionFailed, Locals.set]
    · by_cases invalid : formalRangeRejected h.signature.info h.item = true
      · simp +zetaDelta only [packageHeader, PackageHeader.item] at full missing invalid
        simp +instances [ApplicationPackageCompletion.Native.prefixStep, full, missing, invalid, run, packageHeader, PackageHeader.item,
          prefixCalls, afterPrefix, ApplicationPackageCompletion.Native.failed, completionFailed, Locals.set]
      · by_cases frame : h.frame.position = 0
        all_goals
          simp +zetaDelta only [packageHeader, PackageHeader.item] at full missing invalid frame
          simp +instances [ApplicationPackageCompletion.Native.prefixStep, full, missing, invalid, frame, run, packageHeader,
            PackageHeader.item, prefixCalls, afterPrefix, ApplicationPackageCompletion.Native.failed, completionFailed, Locals.set, entry, sourceBranch_eval]

/-- Interpret exactly the rendered original declarations and prefix commands
before entering the source-selected new branch. This equality includes early
failure and preserves every write already performed by the signature reader. -/
theorem original_prefix (expression : RunExpression) (routines : OrdinaryCalls) (locals : Locals) (fuel : Nat) :
    let calls := prefixCalls routines.primitives
    let initial := ApplicationPackageCompletion.Native.initializedLocals calls locals
    ((ApplicationPackageCompletion.Native.prefixCommands.eval
      (ApplicationPackageCompletion.Native.modelFunctions calls) (ApplicationPackageCompletion.Native.modelProcedures calls)
        fuel initial).map (afterPrefix expression routines)) =
      some (run expression routines (locals .source "text") (locals .state "globals") (locals .metadata "info")) := by
  let calls := prefixCalls routines.primitives
  let initial := ApplicationPackageCompletion.Native.initializedLocals calls locals
  obtain ⟨original, text, globals, info⟩ := ApplicationPackageCompletion.Native.initialized_inputs calls locals
  dsimp only
  rw [ApplicationPackageCompletion.Native.prefixCommands_meaning, Option.map_some,
    after_prefix expression routines initial original.1]
  dsimp only [initial]
  rw [text, globals, info]

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
