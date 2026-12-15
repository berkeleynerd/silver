module

public import Silver.ProtectedPackageSpecificationNative
public import Silver.ApplicationPackageDeclarationsSpecificationIteration

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.Native
open Compose PackageBindings ApplicationNative ApplicationPackageDeclarations Control SpecificationNative ApplicationPackageNames
open ApplicationPackageProcedure (ProcedureCalls)

set_option backward.dsimp.instances true

private def entered (locals : Locals) (result : SpecificationResult) : Locals :=
  (locals.set .state "exports" result.exports).set .metadata "info" result.info

private theorem apply_protected (calls : SpecificationCalls) (procedures : ProcedureCalls) (backing : Backing)
    (locals : Locals) (next returned exited : Locals → α) :
    protectedBranch.eval (functions calls) procedures backing locals next returned exited =
    let result := procedures.protectedSpec (locals .source "text") (locals .state "exports") (locals .metadata "info")
    let store := entered locals result
    if result.exports.position = 0 then returned store else next store := by
  unfold protectedBranch
  spec_values
  spec_lookups
  simp only [entered, decide_eq_true_eq]

private theorem export_control (calls : SpecificationCalls) (procedures : ProcedureCalls) (backing : Backing)
    (locals : Locals) (next returned exited : Locals → α) :
    allowedExportBranch.eval (functions calls) procedures backing locals next returned exited =
    if (locals .metadata "info").protectedObject ≠ {} then returned (locals.set .state "exports" invalidState)
    else exportBranch.eval (functions calls) procedures backing locals next returned exited := by
  unfold allowedExportBranch exportBranch
  generalize subtypeBranch = sub
  generalize objectBranch = obj
  generalize storeExport = save
  spec_values
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases empty : (locals .metadata "info").protectedObject = {} <;> simp [empty]

/-- The native alternative can be compared to the established ordinary loop
without duplicating the semantics of package signatures, exports or subtypes. -/
theorem iteration_dispatch (calls : SpecificationCalls) (procedures : ProcedureCalls) (backing : Backing)
    (locals : Locals) (next returned exited : Locals → α) :
    packageIteration.eval (functions calls) procedures backing locals next returned exited =
    let source := locals .source "text"
    let pos := (locals .state "exports").position
    let saved := savedBefore locals
    let ordinary := iteration.eval (functions calls) procedures backing locals next returned exited
    if calls.take source pos (.word "end") ≠ 0 then ordinary
    else if calls.word source pos "protected" ≠ 0 then
      protectedBranch.eval (functions calls) procedures backing saved
        (fun store => progressCheck.eval (functions calls) procedures backing store next returned exited) returned exited
    else if (locals .metadata "info").protectedObject ≠ {} ∧
        calls.take source pos (.word "function") = 0 ∧ calls.take source pos (.word "procedure") = 0 then
      returned (saved.set .state "exports" invalidState)
    else ordinary := by
  rw [iteration_control]
  unfold packageIteration
  generalize signatureBranch = routine
  generalize progressCheck = guard
  generalize protectedBranch = protectedCall
  dsimp only [savedBefore]
  spec_values
  spec_lookups
  rw [export_control]
  simp only [Locals.set, reduceCtorEq, ↓reduceDIte,
    Bool.or_eq_true, decide_eq_true_eq]
  split <;> try rfl
  split <;> try rfl
  by_cases routineCall : calls.take (locals .source "text") (locals .state "exports").position (.word "function") ≠ 0 ∨
      calls.take (locals .source "text") (locals .state "exports").position (.word "procedure") ≠ 0
  · rcases routineCall with fn | proc
    · simp [fn]
    · simp [proc]
  · simp only [not_or, ne_eq, Decidable.not_not] at routineCall
    simp [routineCall.1, routineCall.2]

def modelProcedures (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls) : ProcedureCalls :=
  {other with signature := readSignature, protectedSpec := read reader, memberSignature := readMemberSignature}

private theorem protected_observation (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (locals : Locals) (next : Source → SpecificationState → α)
    (returned : SpecificationResult → α) (exited : Source → SpecificationState → α) :
    let calls := modelSpecificationCalls reader
    let procedures := modelProcedures reader other
    let advance := fun store => next (store .source "text") (projectState store)
    let reject := fun store => returned (projectResult store)
    let stop := fun store => exited (store .source "text") (projectState store)
    protectedBranch.eval (functions calls) procedures backing (savedBefore locals)
      (fun store => progressCheck.eval (functions calls) procedures backing store advance reject stop) reject stop =
    observeStep (locals .source "text") next returned exited
      (protectedItem reader (locals .source "text") (projectState locals)) := by
  dsimp only
  rw [apply_protected]
  simp only [modelProcedures, savedBefore, Locals.set, reduceCtorEq, ↓reduceDIte, protectedItem]
  dsimp only [projectState]
  by_cases bad : (read reader (locals .source "text") (locals .state "exports") (locals .metadata "info")).exports.position = 0
  · simp only [bad, ↓reduceIte, observeStep]
    rfl
  · simp only [bad, ↓reduceIte]
    exact (progress_observation (modelSpecificationCalls reader) (modelProcedures reader other) backing _ next returned exited).trans rfl

theorem package_iteration_observation (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (locals : Locals) (next : Source → SpecificationState → α)
    (returned : SpecificationResult → α) (exited : Source → SpecificationState → α) :
    packageIteration.eval (functions (modelSpecificationCalls reader)) (modelProcedures reader other) backing locals
      (fun store => next (store .source "text") (projectState store))
      (fun store => returned (projectResult store))
      (fun store => exited (store .source "text") (projectState store)) =
    observeStep (locals .source "text") next returned exited
      (packageStep reader (locals .source "text") (projectState locals)) := by
  rw [iteration_dispatch]
  simp only [iteration_observation, protected_observation]
  have raw : rawCalls (modelSpecificationCalls reader) (modelProcedures reader other) =
      modelSpecificationCalls reader := rfl
  rw [raw]
  let source := locals .source "text"
  let state := projectState locals
  let pos := state.exports.position
  change (if tokenAfter source pos (.word "end") ≠ 0 then _ else _) =
    observeStep source next returned exited (packageStep reader source state)
  by_cases ended : tokenAfter source pos (.word "end") ≠ 0
  · have base : specificationStep (modelSpecificationCalls reader) source state = .ready state := by
      unfold specificationStep
      change (if tokenAfter source pos (.word "end") ≠ 0 then _ else _) = _
      rw [ite_eq_left ended]
    rw [ite_eq_left ended]
    change observeStep source next returned exited (specificationStep _ source state) = _
    rw [base]
    dsimp only [packageStep]
    rw [ite_eq_left ended]
  · rw [ite_eq_right ended]
    dsimp only [packageStep]
    rw [ite_eq_right ended]
    by_cases protectedWord : packageWord source pos "protected" ≠ 0
    · change (if packageWord source pos "protected" ≠ 0 then _ else _) = _
      rw [ite_eq_left protectedWord, ite_eq_left protectedWord]
    · change (if packageWord source pos "protected" ≠ 0 then _ else _) = _
      rw [ite_eq_right protectedWord, ite_eq_right protectedWord]
      by_cases closed : state.info.protectedObject ≠ {} ∧ tokenAfter source pos (.word "function") = 0 ∧
          tokenAfter source pos (.word "procedure") = 0
      · change (if state.info.protectedObject ≠ {} ∧ tokenAfter source pos (.word "function") = 0 ∧
            tokenAfter source pos (.word "procedure") = 0 then _ else _) = _
        rw [ite_eq_left closed, ite_eq_left closed]
        rfl
      · change (if state.info.protectedObject ≠ {} ∧ tokenAfter source pos (.word "function") = 0 ∧
            tokenAfter source pos (.word "procedure") = 0 then _ else _) = _
        rw [ite_eq_right closed, ite_eq_right closed]

end Silver.Packages.ProtectedObjects.Specification.Native
