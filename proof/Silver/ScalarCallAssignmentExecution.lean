module

public import Silver.ScalarCallMixedAssignments
public import Silver.ApplicationPackageFunctionAssignment

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate PackageBindings

/-- The original body reader interprets inherited length tests against the
same scalar and array snapshot used for every reached branch. -/
noncomputable def physicalReaders (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (initials : ArrayBindings.Initials) (bodies : Bodies) (tv : Compose.Expressions.ValidText file.prefixBytes)
    (nv : Compose.Expressions.ValidNames file.prefixBytes ctx.names) : ReachedReaders file.prefixBytes :=
  reachedSource file ctx catalog mask (fun f => ctx.flow f initials) bodies (reachedInherited file.prefixBytes ctx initials tv nv)

theorem physicalReaders_valid {file : OriginalFile} {ctx : ParseContext} {catalog mask initials bodies tv nv}
    (original : file.Valid) (names : Compose.NamesBoundsValid ctx.names) (normal : Compose.NamesNormal ctx.names)
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (arrays : ctx.ArraysReady file.prefixBytes) :
    (physicalReaders file ctx catalog mask initials bodies tv nv).Valid ctx (fun f => ctx.flow f initials) bodies := by
  apply reachedDepth_valid
  exact ⟨original, names, base, fun a b => ctx.flow_join a b initials, modelsRefinement_flow ctx initials base.size,
    fun f => ctx.flow_path f initials, fun f value => ctx.flow_withPath f value initials,
    fun first bound compatible within source => reachedInherited_valid normal base arrays first bound compatible within source⟩

namespace Assignments
open ApplicationPackageBodies.Basic

def Rhs.domain : Rhs → ScalarType
  | .integer v => .integer v.bounds
  | .boolean _ => .boolean

theorem Rhs.callResult_domain (rhs : Rhs) : callResultDomain rhs.callResult = rhs.domain := by cases rhs <;> rfl

def Rhs.evaluate (rhs : Rhs) (ctx : ParseContext) (bodies : Bodies) (state : State) : Option ScalarFunctions.Value :=
  rhs.expression.term.evaluate (evaluateAt (expressionActualOps (callerAt ctx)) rhs.expression.nested bodies) state

def Rhs.checkedWrite (rhs : Rhs) (ctx : ParseContext) (bodies : Bodies) (target : Target) (state : State) : Option State :=
  (rhs.evaluate ctx bodies state).bind fun value => target.checkedWrite value state

/-- Static summaries may use the declarations at check time. Evaluation uses
bodies from the actual reached private frame, including for a whole RHS call. -/
theorem At.evaluated {file ctx r model static scan rhs} (source : At file ctx r model static scan rhs)
    (valid : r.Valid ctx model static) (start : file.first ≤ scalarAssignmentStart file.prefixBytes scan)
    (bound : scalarAssignmentStart file.prefixBytes scan ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount scan.facts) (within : scan.facts.path.Bounded)
    {reached : Bodies} (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound ((callerAt ctx).Allows f))
    {state : State} (allowed : (callerAt ctx).Allows (model scan.facts) state) :
    ∃ value, rhs.evaluate ctx reached state = some value ∧ rhs.domain.Contains value := by
  obtain ⟨original, checked⟩ := source.source_and_check valid start bound compatible within
  have agree := checked_execution (expressionActualOps_sound (callerAt ctx)) original.readable safe
  have declarations := checkAt_declarations (expressionActualOps (callerAt ctx)) rhs.expression.nested same
  cases rhs with
  | integer v =>
    change v.original.value.term.infer _ (model scan.facts) = some v.bounds at checked
    rw [show checkAt _ v.original.value.entries static = _ from declarations] at checked
    obtain ⟨n, evaluated, fits⟩ := v.original.value.term.sound agree allowed checked
    exact ⟨.integer n, congrArg (Option.map ScalarFunctions.Value.integer) evaluated, fits⟩
  | boolean v =>
    change v.original.value.term.analyze (callerAt ctx) _ (model scan.facts) = some _ at checked
    rw [show checkAt _ v.original.value.entries static = _ from declarations] at checked
    obtain ⟨flag, evaluated, _⟩ := v.original.value.term.sound agree original.term allowed checked
    exact ⟨.boolean flag, congrArg (Option.map ScalarFunctions.Value.boolean) evaluated, trivial⟩

/-- The selected mixed RHS uses the same checked Integer or Boolean store
transition as the previous whole-call assignment. An Integer write updates
both executable ranges and the reached store. A Boolean writes only its flag. -/
theorem At.checked_execution {file ctx r static scan rhs} (source : At file ctx r (fun f => ctx.flow f) static scan rhs)
    (valid : r.Valid ctx (fun f => ctx.flow f) static) (start : file.first ≤ scalarAssignmentStart file.prefixBytes scan)
    (bound : scalarAssignmentStart file.prefixBytes scan ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount scan.facts) (within : scan.facts.path.Bounded)
    (base : ScalarMetadata.BaseReady ctx.scalarNames ctx.declarationCount) (flags : ctx.booleanNames.length ≤ BooleanBindings.maxBindings)
    (bodyMode : ctx.elaborating = false) (accepted : (rhs.scan file.prefixBytes ctx scan).position ≠ 0)
    {reached : Bodies} (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound ((callerAt ctx).Allows f))
    {state : State} (allowed : (callerAt ctx).Allows (ctx.flow scan.facts) state) (declared : Integer.Fits ctx.analysis.declared state.integers) :
    let target := functionAssignmentTarget file.prefixBytes ctx scan
    let output := ctx.flow (rhs.scan file.prefixBytes ctx scan).facts
    target.identity ≠ 0 ∧ target.after rhs.domain (ctx.flow scan.facts) = output ∧
    ∃ value, rhs.evaluate ctx reached state = some value ∧ rhs.domain.Contains value ∧
      rhs.checkedWrite ctx reached target state = some (target.write value state) ∧
      Integer.Fits ctx.analysis.declared (target.write value state).integers ∧
      Integer.Fits output.scalars (target.write value state).integers := by
  have earlier := source.projected_call
  have positive := earlier ▸ accepted
  obtain ⟨identity, typed, update⟩ := assignment_result_checks (text := file.prefixBytes) base flags compatible.count bodyMode positive
  rw [Rhs.callResult_domain] at typed update
  rw [← earlier] at update
  obtain ⟨v, evaluated, fits⟩ := source.evaluated valid start bound compatible within same safe allowed
  have written := Target.checkedWrite_agrees typed fits (state := state)
  have invariant := Target.check_write_fits typed fits declared allowed.2.2.choose_spec.2
  rw [update] at invariant
  exact ⟨identity, update, v, evaluated, fits, by simp only [Rhs.checkedWrite, evaluated, Option.bind_some, written], invariant⟩

end Assignments
end Silver.ScalarFunctions.Occurrence.Mixed
