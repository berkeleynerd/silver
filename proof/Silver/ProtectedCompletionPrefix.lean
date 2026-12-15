module

public import Silver.ProtectedCompletion
public import Silver.ScalarExpressionFunctionPackagePrefixNative

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate ApplicationPackages ApplicationNative ApplicationPackageProcedure
open ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- The shared typed prefix returns both in-out parameters on every failure.
Its successful state supplies the actual signature, frame and completion
ordinal to the current protected-aware branch. -/
def afterPrefix (expression : RunExpression) (calls : Calls) (out : Outcome) : CompletionResult :=
  let locals := out.locals
  let globals := locals .state "globals"
  let info := locals .metadata "info"
  if out.returned then ⟨globals, info⟩ else
    let h : PackageHeader := ⟨locals .number "index", ⟨info, locals .state "header"⟩, locals .state "frame"⟩
    let original := {globals with position := locals .number "original"}
    match arm expression calls (locals .source "text") original h with
    | none => completionFailed info
    | some result => result.install h globals

set_option backward.dsimp.instances true

private theorem after_prefix (expression : RunExpression) (calls : Calls) (locals : Locals)
    (entry : locals .number "original" = (locals .state "globals").position) :
    afterPrefix expression calls
      (ApplicationPackageCompletion.Native.prefixStep (prefixCalls calls.ordinary.primitives) locals) =
      run expression calls (locals .source "text") (locals .state "globals") (locals .metadata "info") := by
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
      simp +instances [ApplicationPackageCompletion.Native.prefixStep, full, missing, run, packageHeader,
        prefixCalls, afterPrefix, ApplicationPackageCompletion.Native.failed, completionFailed, Locals.set]
    · by_cases invalid : formalRangeRejected h.signature.info h.item = true
      · simp +zetaDelta only [packageHeader, PackageHeader.item] at full missing invalid
        simp +instances [ApplicationPackageCompletion.Native.prefixStep, full, missing, invalid, run,
          packageHeader, PackageHeader.item, prefixCalls, afterPrefix,
          ApplicationPackageCompletion.Native.failed, completionFailed, Locals.set]
      · by_cases frame : h.frame.position = 0
        all_goals
          simp +zetaDelta only [packageHeader, PackageHeader.item] at full missing invalid frame
          simp +instances [ApplicationPackageCompletion.Native.prefixStep, full, missing, invalid, frame,
            run, packageHeader, PackageHeader.item, prefixCalls, afterPrefix,
            ApplicationPackageCompletion.Native.failed, completionFailed, Locals.set, entry] <;> rfl

/-- The original typed prefix and current completion agree for arbitrary
incoming metadata, including early exits after a partially written signature.
This is the prefix bridge; the separate branch/source certificates bind the
remaining completion stages. -/
theorem original_prefix (expression : RunExpression) (calls : Calls) (locals : Locals) (fuel : Nat) :
    let primitives := prefixCalls calls.ordinary.primitives
    let initial := ApplicationPackageCompletion.Native.initializedLocals primitives locals
    ((ApplicationPackageCompletion.Native.prefixCommands.eval
      (ApplicationPackageCompletion.Native.modelFunctions primitives)
      (ApplicationPackageCompletion.Native.modelProcedures primitives) fuel initial).map
        (afterPrefix expression calls)) =
      some (run expression calls (locals .source "text") (locals .state "globals") (locals .metadata "info")) := by
  let primitives := prefixCalls calls.ordinary.primitives
  let initial := ApplicationPackageCompletion.Native.initializedLocals primitives locals
  obtain ⟨original, text, globals, info⟩ := ApplicationPackageCompletion.Native.initialized_inputs primitives locals
  dsimp only
  rw [ApplicationPackageCompletion.Native.prefixCommands_meaning, Option.map_some,
    after_prefix expression calls initial original.1]
  dsimp only [initial]
  rw [text, globals, info]

end Silver.Packages.ProtectedObjects.Completion
