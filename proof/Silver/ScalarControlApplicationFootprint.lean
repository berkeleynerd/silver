module

public import Silver.ScalarControlApplicationBasicFootprint
public import Silver.ScalarControlApplicationLoopFootprint
public import Silver.ScalarControlApplicationProcedureFootprint

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ControlBlocks ExpressionFunctions ApplicationPackageSourceEffects EffectSummaries
open Ordinary (OriginalBody Scope)

/-- Both native masks advance in physical visit order. Each semantic effect
belongs to the actual returned mask, including effects of either branch and
of the loop body checked under its copied frame. -/
theorem MaskTrace.coverage {file ctx catalog bodies lengths initial code final frame prior}
    (trace : MaskTrace file ctx catalog bodies lengths initial code final)
    (env : FootprintFrame ctx catalog frame prior) :
    MaskCoverage catalog.library initial (code.footprint frame prior) final := by
  induction trace with
  | empty => exact MaskCoverage.empty _ _
  | basic source _ _ tail => exact (basic_coverage env source).sequence (tail env)
  | procedure source context _ tail => exact (procedure_coverage env context source).sequence (tail env)
  | conditional _ _ _ _ yes no tail =>
    exact (env.guard _ _).sequence (((yes env).sequence (no env)).sequence (tail env))
  | iteration source selected _ fresh _ _ inside tail =>
    exact (loop_coverage env source selected).sequence ((inside (env.inner _ (fresh env.role))).sequence (tail env))

theorem footprint_frame {file p scope before prior} (entry : OriginalBody.Entry (file := file) p scope before)
    (role : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)) (closed : ClosedFunctionContext scope.ctx)
    (stored : prior.StoredReads scope.catalog.library) : FootprintFrame scope.ctx scope.catalog p.layout prior := by
  obtain ⟨bound, equal, _⟩ := package_frame (caller_at entry) role
  refine ⟨role, closed, entry.library.2.2.2.2.1, stored, bound, ?_⟩
  rw [show p.layout = layout bound scope.catalog.library scope.ctx from equal]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- A positive return from the ranked package reader constructs one block
with source correspondence, the reached procedure table and permission, and
a footprint covered by the native read and write masks. -/
theorem body_footprint {file} (p : OriginalBody file) {scope before stop required env}
    (family : Family p scope) (entry : p.Entry scope before) (states : PriorStates scope before)
    (role : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)) (closed : ClosedFunctionContext scope.ctx)
    (tables : scope.tables.Matches env) (stored : env.functions.StoredReads scope.catalog.library)
    (accepted : (body p scope before stop required).scan.position ≠ 0) :
    let out := body p scope before stop required
    (∃ code, Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout
      (p.sources.lengths [] scope.ctx) before code out ∧ p.Traits scope before.allowProcedureCalls code ∧ code.CallsMatch env ∧
      Included (code.footprint p.layout env.functions) (scanEffects scope.catalog.library out) ∧
      MaskTrace file scope.ctx scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths []) (masks before) code (masks out)) ∧
    Included (scanEffects scope.catalog.library before) (scanEffects scope.catalog.library out) ∧
    out.allowProcedureCalls = before.allowProcedureCalls ∧ p.Entry scope out ∧ atBodyStop file.prefixBytes out.scan.position stop = true ∧
    before.scan.position ≤ out.scan.position ∧ (required = true → before.scan.position < out.scan.position) := by
  obtain ⟨result, stopped, advanced⟩ := body_reading p family entry states accepted
  obtain ⟨code, source, traits, trace⟩ := result.trace.decoded
  have effects := trace.coverage (footprint_frame entry role closed stored)
  exact ⟨⟨code, source, traits, tables.block traits.2.2.2, effects.block, trace⟩, effects.prior,
    result.flag, result.entry, stopped, result.forward, advanced⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
