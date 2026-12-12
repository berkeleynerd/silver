module

public import Silver.ScalarExpressionFunctionPackageEffects
public import Silver.ScalarExpressionFunctionPackageShape
public import Silver.ScalarCallReadEffectCalls
public import Silver.ApplicationPackageConstantSeedValues

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence Packages ApplicationPackageInitializers

theorem Result.evaluate_input (result : Result) (caller : Caller) (bodies : Bodies) (state : State) :
    result.evaluate caller bodies state =
      result.originalInput.value.term.evaluate
        (evaluateAt (expressionActualOps caller) result.originalInput.value.nested bodies) state := by
  cases result <;> rfl

/-- Both invocation frames receive the same specification constants, even
when their private objects have different values outside the body footprint. -/
theorem constantSeeds_agree {cells : List Cell} {left right : SharedState}
    (agree : SharedAgreement cells left right) (seeds : List ConstantSeed) :
    SharedAgreement cells (initializeLocals left (seeds.map ConstantSeed.initializer))
      (initializeLocals right (seeds.map ConstantSeed.initializer)) := by
  induction seeds generalizing left right with
  | nil => exact agree
  | cons seed rest ih =>
    cases seed <;> apply ih <;> exact agree.write _ _

theorem packageFunction_local {file : OriginalFile} {h : PackageHeader} {prior : Prefix} {body : CheckedBody}
    {inputs : List InputBinding} {seeds : List ConstantSeed}
    (validPrefix : prior.Valid h.signature.info.stateSchema) (capacity : h.signature.info.states.length ≤ PackageBindings.maxStates)
    (stored : prior.StoredReads h.signature.info) (schema : h.signature.info.stateSchema.Valid)
    (bindings : ∀ input ∈ inputs, input.Valid) (domains : inputs.map InputBinding.domain = h.valueSignature.formals)
    (constants : ∀ seed ∈ seeds, seed.Valid) (shaped : PackageShape.Input body.result.originalInput.value) :
    (h.function file prior body inputs (seeds.map ConstantSeed.initializer)).LocalOn h.signature.info.stateSchema := by
  intro left right leftFit rightFit values permitted same
  have args : ArgumentsFit (inputs.map InputBinding.domain) values := domains.symm ▸ permitted
  let initial : SharedRanges := ⟨h.signature.info.stateSchema.integerRanges, inputRangesFrom Integer.emptyRanges inputs⟩
  let arguments :=  bindInputs Initializers.emptyFrame inputs values
  let enter (frame : Frame) := initializeLocals ⟨frame, arguments⟩ (seeds.map ConstantSeed.initializer)
  have load (frame : Frame) (fit : h.signature.info.stateSchema.Fits frame) :
      checkedInitializeLocals ⟨frame, arguments⟩ (seeds.map ConstantSeed.initializer) = some (enter frame) :=
    (checkInitializers_sound (constant_seeds_check seeds initial constants) (constant_seeds_readable seeds)
      (invocation_inputs_full_domain schema fit bindings args)).2.2
  let ctx : ReadEffects.Context := ⟨h.context, h.catalog, none⟩
  let operand := body.result.originalInput.value
  have privateRole : ctx.catalog.role = Visibility.Role.packageRoutine ∨ ctx.catalog.role = Visibility.Role.protectedAction := by
    cases inside : h.inAction <;> simp [ctx, PackageHeader.catalog, inside]
  have covered := ReadEffects.complete_covered ctx (Or.inr privateRole) capacity file.prefixBytes.length prior.reads
    stored.covered operand.term operand.nested
  let cells := ReadEffects.Footprint.complete (h.layout file) prior.reads operand.term operand.nested
  have initialAgree : SharedAgreement cells ⟨left, arguments⟩ ⟨right, arguments⟩ := ⟨same.mono covered, rfl⟩
  have agreement : SharedAgreement cells (enter left) (enter right) := constantSeeds_agree initialAgree seeds
  have unchanged (frame : Frame) : (enter frame).globals = frame := initializeLocals_globals _ _
  have fitting (frame : Frame) (fit : h.signature.info.stateSchema.Fits frame) :
      h.signature.info.stateSchema.Fits (enter frame).globals := by rwa [unchanged]
  have evaluated := ReadEffects.Locality.complete_agrees (scalarState Initializers.emptyFrame) (h.layout file)
    (callerAt h.context) operand.nested operand.term validPrefix (fitting left leftFit) (fitting right rightFit)
    shaped.1 shaped.2 agreement
  change ((checkedInitializeLocals ⟨left, arguments⟩ (seeds.map ConstantSeed.initializer)).bind _) =
      ((checkedInitializeLocals ⟨right, arguments⟩ (seeds.map ConstantSeed.initializer)).bind _)
  rw [load left leftFit, load right rightFit]
  simp only [Option.bind_some, Result.evaluate_input]
  rw [unchanged left, unchanged right] at evaluated
  exact evaluated.symm

end Silver.ScalarFunctions.ExpressionFunctions
