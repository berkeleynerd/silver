module

public import Silver.ScalarCallNativeInput
public import Silver.ScalarCallAssignmentExecution
public import Silver.PredicateChecks

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeInput
open Predicate PackageBindings ScalarReadEffects

structure Policy where
  mask : NameSpan := ⟨0, 0⟩
  mode : ScalarExpression.ArrayReadMode := .allElements
  watch : WatchedObject := none

def ordinary : Policy := {}

/-- Array mode is passed to both scalar readers. The caller supplies the
original initializer snapshot through its flow model and inherited grammar. -/
noncomputable def callsAt (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : Policy) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) : Calls :=
  let readers := reachedSource file ctx catalog policy.mask model bodies lengths
  concrete file ctx catalog policy.mask policy.watch facts model bodies
    (readers.integer policy.mode facts) (readers.condition policy.mode)

noncomputable def readAt (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : Policy) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (formal : FunctionBindings.Formal) (p : Nat) :
    Option (ParsedInput ReadExpression) :=
  let readers := reachedSource file ctx catalog policy.mask model bodies lengths
  readReachedInput file ctx policy.mask facts model bodies
    (readers.integer policy.mode facts) (readers.condition policy.mode) formal p

theorem reached_projection {file ctx catalog policy facts model bodies lengths formal p}
    (bounded : p ≤ file.prefixBytes.length + 1) :
    implementation.eval (callsAt file ctx catalog policy facts model bodies lengths) formal p =
      projected ⟨ctx, catalog, policy.watch⟩ (readAt file ctx catalog policy facts model bodies lengths formal p) := by
  apply input_projection file ctx catalog policy.mask policy.watch facts model bodies _ _ formal p bounded
  intro value source
  exact ((reachedSource_unfold (file := file) (ctx := ctx) (catalog := catalog) (mask := policy.mask)
    (model := model) (bodies := bodies) (lengths := lengths)).1.integer policy.mode facts
    (Nat.zero_le _) bounded source).2

def obligations (input : ParsedInput ReadExpression) (caller : Caller) (bodies : Bodies)
    (flow : Flow) (domain : ScalarType) : List Obligation :=
  input.value.term.obligations caller (checkAt (expressionActualOps caller) input.value.nested bodies)
    (expressionCallObligations caller input.value.nested bodies) flow domain

def checks (input : ParsedInput ReadExpression) (caller : Caller) (bodies : Bodies)
    (flow : Flow) (domain : ScalarType) : List Check :=
  (obligations input caller bodies flow domain).map Check.path

theorem checked_schemas {input caller bodies flow domain}
    (checked : input.value.term.check caller (checkAt (expressionActualOps caller) input.value.nested bodies) flow domain = true) :
    discharged (obligations input caller bodies flow domain) = true ∧
      ∀ check ∈ checks input caller bodies flow domain, check.InFragment := by
  have discharged := expressionActualObligations_complete caller _ _
    (expressionCallObligations_complete caller input.value.nested bodies) flow domain input.value.term checked
  refine ⟨discharged, ?_⟩
  intro check member
  obtain ⟨schema, present, rfl⟩ := List.mem_map.mp member
  exact List.all_eq_true.mp discharged schema present

theorem checked_execution {file caller p input static reached flow domain}
    (source : PayloadFacts file caller p input)
    (checked : input.value.term.check caller (checkAt (expressionActualOps caller) input.value.nested static) flow domain = true)
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound (caller.Allows f))
    {state} (allowed : caller.Allows flow state) :
    ∃ value, input.value.term.evaluate (evaluateAt (expressionActualOps caller) input.value.nested reached) state = some value ∧
      domain.Contains value := by
  rw [checkAt_declarations (expressionActualOps caller) input.value.nested same] at checked
  exact expressionActualOps_sound caller _ _
    (Occurrence.checked_execution (expressionActualOps_sound caller) source.readable safe)
    flow domain input.value.term source.term checked state allowed

/-- A successful original native input gives both its source payload and
all expression/actual/conversion checks, on the caller's original incoming flow. -/
theorem readAt_checked {file ctx catalog policy facts bodies lengths formal p input}
    (readers : (reachedSource file ctx catalog policy.mask (fun f => ctx.flow f) bodies lengths).Valid
      ctx (fun f => ctx.flow f) bodies)
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) (arrays : ctx.ArraysReady file.prefixBytes) (bodyMode : ctx.elaborating = false)
    (read : readAt file ctx catalog policy facts (fun f => ctx.flow f) bodies lengths formal p = some input) :
    PayloadFacts file (callerAt ctx) p input ∧
      input.value.term.check (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) input.value.nested bodies)
        (ctx.flow facts) (formalType formal ctx.arrayTypes) = true ∧
      discharged (obligations input (callerAt ctx) bodies (ctx.flow facts) (formalType formal ctx.arrayTypes)) = true := by
  obtain ⟨source, checked⟩ := readReachedInput_body read started bounded
    (readers.integer policy.mode facts compatible within) (readers.condition policy.mode) compatible within arrays bodyMode
  exact ⟨source, checked, (checked_schemas checked).1⟩

end Silver.ScalarFunctions.Occurrence.Mixed.NativeInput
