module

public import Silver.ProtectedApplicationBasicOriginal
public import Silver.ProtectedGetterExecution

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed ScalarExpression.Native

theorem rhs_range {file : OriginalFile} (site : BasicStatement.Site file)
    (start : file.first ≤ site.before.scan.position)
    (bound : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (present : (frame site).rhs ≠ 0) :
    file.first ≤ (frame site).rhs ∧ (frame site).rhs ≤ file.prefixBytes.length + 1 := by
  let first := skipAt file.prefixBytes site.before.scan.position
  let after := nameAfter file.prefixBytes first
  change fixedAfter file.prefixBytes after ":=" false ≠ 0 at present
  have name := Expressions.model_name_advances file.prefixBytes first (fixedAfter_nonzero present)
  have skipped := skipAt_advances file.prefixBytes site.before.scan.position bound (Nat.ne_of_gt name.1)
  have step := Expressions.model_fixed_advances file.prefixBytes after ":=" false
    (Expressions.model_name_valid file.prefixBytes first) (by decide) present
  exact ⟨Nat.le_trans start (Nat.le_trans skipped (Nat.le_of_lt (Nat.lt_trans name.2 step))), rhs_bounded site⟩

/-- Every actual is checked by the same original native input reader as the
procedure path, with the reached flow and ordinary nested-call policy. -/
theorem input_checked {file : OriginalFile} (site : BasicStatement.Site file)
    (context : ProcedureCallNative.Context site.sources site.procedure) {formal position value}
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (source : (inputs site).At formal position value) :
    PayloadFacts file (callerAt site.ctx.model) position value ∧
      value.value.term.check (callerAt site.ctx.model)
        (checkAt (expressionActualOps (callerAt site.ctx.model)) value.value.nested (site.sources.bodies site.catalog))
        (site.ctx.model.flow site.before.scan.facts) (formalType formal site.ctx.model.arrayTypes) = true := by
  have read := ((inputs site).recognizes formal position value bounded).mpr source
  change NativeInput.readAt file site.ctx.model site.catalog NativeInput.ordinary site.before.scan.facts
    (site.sources.model [] site.ctx.model) (site.sources.bodies site.catalog) (site.sources.lengths [] site.ctx.model)
    formal position = some value at read
  have flow : site.sources.model [] site.ctx.model = site.ctx.model.flow := context.flow
  rw [flow] at read
  have checked := NativeInput.readAt_checked context.readers started bounded context.compatible
    context.within context.arrays context.body read
  exact ⟨checked.1, checked.2.1⟩

/-- The actual successful native getter supplies its source call and all
checks. Callers provide the reached declaration environment, never separate
assumptions about the actual expressions or formal ordering. -/
theorem getter_checked {file : OriginalFile} (site : BasicStatement.Site file)
    (context : ProcedureCallNative.Context site.sources site.procedure) (valid : file.Valid)
    (start : file.first ≤ site.before.scan.position)
    (bound : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (assignment : (frame site).rhs ≠ 0)
    (completed : site.catalog.library.completed ≤ site.catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup site.catalog site.ctx.model.arrayTypes)
      (site.sources.bodies site.catalog))
    (present : ((originalCalls site).getter (frame site).rhs (frame site).kind).after ≠ 0) :
    ∃ call,
      Getter.At file site.ctx.model site.catalog (inputs site) (frame site).rhs (frame site).kind call ∧
      (originalCalls site).getter (frame site).rhs (frame site).kind =
        UserCall.parsedCall file site.ctx.model site.catalog NativeInput.ordinary.watch
          (frame site).rhs (frame site).kind call ∧
      checkAt (expressionActualOps (callerAt site.ctx.model))
        (call.materialize file (frame site).rhs (frame site).kind).nested (site.sources.bodies site.catalog)
        (site.ctx.model.flow site.before.scan.facts)
        (call.entry file (frame site).rhs (frame site).kind ReadExpression.term).key =
          some (resultType (sourceSignature site.catalog call.header.callee)) := by
  obtain ⟨call, source, value⟩ := original_getter site present
  have range := rhs_range site start bound assignment
  refine ⟨call, source, value, source.check_bodies range.1 range.2 valid completed declarations _ ?_⟩
  intro formal position input later last original
  exact input_checked site context (Nat.le_trans range.1 (Nat.le_of_lt later)) last original

/-- This same concrete getter executes against the body environment at the
current invocation, preserving its source occurrence and declared result type. -/
theorem getter_execute {file : OriginalFile} (site : BasicStatement.Site file)
    (context : ProcedureCallNative.Context site.sources site.procedure) (valid : file.Valid)
    (start : file.first ≤ site.before.scan.position)
    (bound : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (assignment : (frame site).rhs ≠ 0)
    (completed : site.catalog.library.completed ≤ site.catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup site.catalog site.ctx.model.arrayTypes)
      (site.sources.bodies site.catalog))
    (present : ((originalCalls site).getter (frame site).rhs (frame site).kind).after ≠ 0)
    (reached : Bodies) (same : SameDeclarations (site.sources.bodies site.catalog) reached)
    (safe : ∀ id body, reached id = some body → ∀ flow, body.Sound ((callerAt site.ctx.model).Allows flow))
    (state : State) (allowed : (callerAt site.ctx.model).Allows (site.ctx.model.flow site.before.scan.facts) state) :
    ∃ call value,
      Getter.At file site.ctx.model site.catalog (inputs site) (frame site).rhs (frame site).kind call ∧
      (originalCalls site).getter (frame site).rhs (frame site).kind =
        UserCall.parsedCall file site.ctx.model site.catalog NativeInput.ordinary.watch
          (frame site).rhs (frame site).kind call ∧
      evaluateAt (expressionActualOps (callerAt site.ctx.model))
        (call.materialize file (frame site).rhs (frame site).kind).nested reached state
        (call.entry file (frame site).rhs (frame site).kind ReadExpression.term).key = some value ∧
      (resultType (sourceSignature site.catalog call.header.callee)).Contains value := by
  obtain ⟨call, source, value⟩ := original_getter site present
  have range := rhs_range site start bound assignment
  obtain ⟨result, ran, typed⟩ := source.execute_bodies range.1 range.2 valid completed declarations
    (fun _ _ _ later last original =>
      input_checked site context (Nat.le_trans range.1 (Nat.le_of_lt later)) last original)
    same safe state allowed
  exact ⟨call, result, source, value, ran, typed⟩

end Silver.Packages.ProtectedObjects.ApplicationBasic
