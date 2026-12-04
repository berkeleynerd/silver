module

public import Silver.ScalarCallRoutineReturn
public import Silver.ScalarCallControlEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
open Predicate Compose Packages PackageBindings ApplicationPackages

/-- The terminal operand retains every nested occurrence. Its evaluator uses
exactly the private frame reached after the written statement sequence. -/
structure Tail where
  statements : ControlBlocks.Block
  returned : ParsedInput ReadExpression

noncomputable def Tail.run (tail : Tail) (ctx : ParseContext) (env : Statements.Environment)
    (layout : FrameLayout) (start : Statements.Runtime) : Option ScalarFunctions.Value := do
  let reached ← ControlBlocks.Block.run ctx env layout start tail.statements
  tail.returned.value.term.evaluate
    (evaluateAt (expressionActualOps (callerAt ctx)) tail.returned.value.nested
      (env.functions.bodies reached.shared.globals)) (reached.state layout)

def Tail.check (tail : Tail) (ctx : ParseContext) (layout : FrameLayout) (static : Bodies) (flow : Flow)
    (domain : ScalarType) : Option (List Obligation) := do
  let reached ← ControlBlocks.Block.check ctx layout static flow tail.statements
  if tail.returned.value.term.check (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) tail.returned.value.nested static) reached.flow domain then
    some (reached.obligations ++ NativeInput.obligations tail.returned (callerAt ctx) static reached.flow domain)
  else none

/-- Both records refer to the same body-exit cursor and facts. There is no
second call-free reading of the return or of the statements before it. -/
structure TailAt (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (layout : FrameLayout) (lengths : ConditionGrammar file.prefixBytes)
    (before : ApplicationScan) (tail : Tail) (after : ApplicationScan)
    (resultType : FunctionTypeResult) : Prop where
  statements : ControlBlocks.Composition file ctx catalog static layout lengths before tail.statements after
  returned : RoutineReturn.read file ctx catalog after.scan static lengths resultType = some tail.returned
  start : file.first ≤ after.scan.position
  bounded : after.scan.position ≤ file.prefixBytes.length + 1
  compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount after.scan.facts
  within : after.scan.facts.path.Bounded

/-- The body and return are checked even when no call executes the routine.
This conclusion needs the original readers, not a fitting invocation value. -/
theorem TailAt.checked {file ctx catalog static layout lengths before tail after resultType}
    (source : TailAt file ctx catalog static layout lengths before tail after resultType)
    (readers : Statements.ReaderFacts file ctx catalog static lengths)
    (arrays : ctx.ArraysReady file.prefixBytes) :
    ∃ checks, tail.check ctx layout static (ctx.flow before.scan.facts) (RoutineReturn.domain resultType) = some checks ∧
      discharged checks = true := by
  obtain ⟨bodyChecks, bodyChecked, bodyDischarged⟩ := source.statements.checked readers
  obtain ⟨_, _, _, returnedChecked, returnedDischarged⟩ := RoutineReturn.source_checks
    readers.readers source.start source.bounded source.compatible source.within arrays readers.body source.returned
  refine ⟨bodyChecks ++ NativeInput.obligations tail.returned (callerAt ctx) static
    (ctx.flow after.scan.facts) (RoutineReturn.domain resultType), ?_, ?_⟩
  · rw [Tail.check, bodyChecked]
    change (if tail.returned.value.term.check (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) tail.returned.value.nested static)
        (ctx.flow after.scan.facts) (RoutineReturn.domain resultType) then some _ else none) = _
    rw [returnedChecked]; rfl
  · rw [discharged_append, bodyDischarged, returnedDischarged]; rfl

/-- Statement and terminal-return obligations are collected from the same
original reading that is executed, over every fitting invocation frame. -/
theorem TailAt.checked_run {file ctx catalog lengths before tail after resultType}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : TailAt file ctx catalog (env.functions.bodies reference) layout lengths before tail after resultType)
    (readers : Statements.ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (arrays : ctx.ArraysReady file.prefixBytes)
    (prior : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema)
    (matched : tail.statements.CallsMatch env) (binders : tail.statements.LocalBinders layout)
    (valid : schema.Valid)
    (frame : layout.Context schema ctx.analysis) {s : Statements.Runtime}
    (fits : s.Fits ctx layout schema (ctx.flow before.scan.facts)) :
    ∃ checks value,
      tail.check ctx layout (env.functions.bodies reference) (ctx.flow before.scan.facts) (RoutineReturn.domain resultType) = some checks ∧
      discharged checks = true ∧ tail.run ctx env layout s = some value ∧
      (RoutineReturn.domain resultType).Contains value := by
  obtain ⟨bodyChecks, bodyChecked, bodyDischarged⟩ := source.statements.checked readers
  obtain ⟨reached, bodyRan, bodyFit⟩ :=
    source.statements.executed readers prior callable matched valid frame fits binders
  obtain ⟨_, _, original, returnedChecked, returnedDischarged⟩ := RoutineReturn.source_checks
    readers.readers source.start source.bounded source.compatible source.within arrays readers.body source.returned
  have permission : (callerAt ctx).Allows (ctx.flow after.scan.facts) (reached.state layout) :=
    ⟨trivial, bodyFit.strings, reached.effects.contains .reject, bodyFit.allowed⟩
  obtain ⟨value, returnedRan, contained⟩ := NativeInput.checked_execution original returnedChecked
    (env.functions.bodies_declarations reference reached.shared.globals)
    (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready prior).sound bodyFit.globals hit _) permission
  refine ⟨bodyChecks ++ NativeInput.obligations tail.returned (callerAt ctx)
    (env.functions.bodies reference) (ctx.flow after.scan.facts) (RoutineReturn.domain resultType), value,
    ?_, ?_, ?_, contained⟩
  · rw [Tail.check, bodyChecked]
    change (if tail.returned.value.term.check (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) tail.returned.value.nested
        (env.functions.bodies reference)) (ctx.flow after.scan.facts) (RoutineReturn.domain resultType)
      then some _ else none) = _
    rw [returnedChecked]
    rfl
  · rw [discharged_append, bodyDischarged, returnedDischarged, Bool.and_self]
  · rw [Tail.run, bodyRan]
    exact returnedRan

end Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
