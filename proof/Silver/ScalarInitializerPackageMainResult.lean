module

public import Silver.ScalarInitializerPackageMainEquations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageMain
open Compose Predicate ApplicationPackages ApplicationPackageMain ApplicationNative ApplicationAdmission

/-- Only the three formal parameters are initialized by this invocation.
The source evaluation theorem covers every initial value of other locals. -/
def invoke (calls : Calls) (ambient : Locals) (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) :=
  eval calls (((ambient.set .bundle "sources" sources).set .state "exports" exports).set .metadata "info" info)

theorem invoke_result (calls : Calls) (ambient : Locals) (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) :
    invoke calls ambient sources exports info = result calls sources exports info :=
  eval_result calls _

private theorem reachedFinish {calls sources exports info} (ok : (result calls sources exports info).accepted = true) :
    let start := entered calls sources exports info
    let context := contextClauses calls.helpers sources info
    result calls sources exports info = finish calls (textOf sources) info (mainDeclaration calls.helpers sources info) start (context.ioWith || context.argumentsWith)
      (scanned calls (textOf sources) info start) := by
  unfold result at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · contradiction
  rename_i imported
  rw [ite_eq_right imported]
  split at ok
  · contradiction
  rename_i head
  rw [ite_eq_right head]
  split at ok
  · contradiction
  rename_i arg
  rw [ite_eq_right arg]
  split at ok
  · contradiction
  exact ite_eq_right (by assumption)

structure Completed (calls : Calls) (text : Source) (info : PackageBindings.Metadata) (declaration : PackageBindings.NameSpan) (start : ParserState)
    (loaded : Bool) (out : ApplicationScan) (answer : AnalysisResult) : Prop where
  ended : ending calls text out ≠ 0
  eof : calls.helpers.skipAt text (ending calls text out) = text.length + 1
  path : calls.helpers.completed out.scan.facts.path = true
  quiet : out.scan.outputOnInvalid = false
  argumentsAvailable : start.dynamicFirst = 0 → out.scan.calledUses.requiresArguments = false
  returned : answer = acceptedResult info declaration start loaded out

/-- The original footer checks the reached end token, the exact EOF and the
completed body path, then copies the native result fields out of their frames. -/
theorem completion {calls sources exports info} (ok : (result calls sources exports info).accepted = true) :
    let text := textOf sources
    let start := entered calls sources exports info
    let out := scanned calls text info start
    let context := contextClauses calls.helpers sources info
    Completed calls text info (mainDeclaration calls.helpers sources info) start (context.ioWith || context.argumentsWith) out (result calls sources exports info) := by
  have reached := reachedFinish ok
  rw [reached] at ok ⊢
  unfold finish at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · contradiction
  rename_i good
  rw [ite_eq_right good]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at good
  refine ⟨good.1.1.1.1, Decidable.of_not_not good.1.1.1.2, ?_, Bool.eq_false_iff.mpr good.1.1.2, ?_, rfl⟩
  · simpa only [Bool.not_eq_false] using good.1.2
  · intro absent
    exact Bool.eq_false_iff.mpr (fun required => good.2 ⟨absent, required⟩)

end Silver.ScalarFunctions.Initializers.PackageMain
