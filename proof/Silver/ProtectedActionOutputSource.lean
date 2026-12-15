module

public import Silver.ProtectedActionInputs
public import Silver.ScalarControlPackageOutputSequence

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionOutputs
open Compose Predicate ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Initializers

/-- The exact expression retained by one original output assignment is
scalar-only and has no nested calls. Its input context is the pre-output
frame, including for output formals that appear later in the prefix. -/
theorem expression {file catalog static formal before after value}
    (source : PackageBody.OutputAt file catalog static formal before after value)
    (closed : ClosedFunctionContext (PackageBody.context before))
    (locked : catalog.role = .protectedAction) : actionExpression value.value = true := by
  have effects : (PackageBody.context before).argumentEffectsAllowed = false := by
    simp only [ParseContext.argumentEffectsAllowed, closed.noArguments]
    rfl
  exact ActionInputs.read (file := file) (ctx := PackageBody.context before)
    (policy := NativeInput.ordinary) (facts := procedurePrefixFacts before.frame 0)
    (model := (PackageBody.context before).flow) (bodies := static)
    (lengths := initializerLengths file.prefixBytes (PackageBody.context before))
    (formal := procedurePrefixFormal (PackageBody.outputFormal formal))
    (position := OutputPrefix.inputStart file.prefixBytes before.frame)
    locked closed.noArrays closed.pure effects
    (ActionExpressions.lengths closed.noNames)
    (fixedAfter_result_bound _ _ ":=" false (by decide)) source.read

/-- Every output expression in the original prefix obeys the protected
grammar. Advancing the source cursor does not expose any output formal to
the remaining right-hand sides. -/
theorem expressions {file info catalog static indices before rows after}
    (locked : catalog.role = .protectedAction)
    (source : PackageBody.OutputsAt file info catalog static indices before rows after) :
    ClosedFunctionContext (PackageBody.context before) →
      rows.all (fun row => actionExpression row.input.value) = true := by
  induction source with
  | nil => intro _; rfl
  | skip _ _ ih => exact ih
  | @add i rest start next rows final value original tail ih =>
    intro closed
    have same : PackageBody.context next = PackageBody.context start := by
      change procedurePrefixContext next.frame 0 = procedurePrefixContext start.frame 0
      have fields := congrArg (fun frame => procedurePrefixContext frame 0) original.fields
      exact fields
    exact Bool.and_eq_true_iff.mpr
      ⟨expression original closed locked, ih (same.symm ▸ closed)⟩

end Silver.Packages.ProtectedObjects.ActionOutputs
