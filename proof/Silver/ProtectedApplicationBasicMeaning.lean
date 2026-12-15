module

public import Silver.ProtectedApplicationBasic

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarReadEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarExpression.Native

/-- The complete committed getter state. In particular no read-effect
projection, including inactive direct-callee bits, is discarded. -/
def assigned (f : Frame) (value : FullResult) : ApplicationScan :=
  let reads := unionReads f.input.readEffect value.reads
  {f.input with
    scan := {f.input.scan with
      position := tokenAfter f.text.bytes value.after (.symbol ";")
      facts := if f.scalar ≠ 0 then f.input.scan.facts.replace f.scalar value.bounds else f.input.scan.facts
      assigned := true}
    reads := reads.stateReads
    watchedObject := reads.watchedObject
    queriesValidity := reads.queriesValidity
    directCallees := reads.directCallees
    writes := stateUnion f.input.writes
      (ReadEffects.bindingRead ⟨f.ctx, f.catalog, none⟩ f.definition f.kind false).stateReads
    acquiresProtected := true}

theorem getter_updated (f : Frame) (value : FullResult) : getter.updated f value = assigned f value := by
  simp only [Getter.updated, getter, List.foldl_cons, List.foldl_nil, GetterField.update, assigned, ApplicationScan.withReadEffect]
  split <;> rfl

theorem getter_rejected (f : Frame) (value : FullResult) :
    getter.rejected f value =
      if f.scalar ≠ 0 then
        !(ScalarExpression.binding f.ctx.scalarNames f.scalar).mutable || value.bounds.isEmpty ||
          !(value.bounds.included (ScalarExpression.binding f.ctx.scalarNames f.scalar).declaredBounds)
      else !(BooleanBindings.binding f.ctx.booleanNames f.flag).mutable := by
  unfold Getter.rejected
  split <;> simp [getter, GetterTest.eval, Bool.or_assoc]

theorem getter_denotation (calls : Calls) (f : Frame) (value : FullResult) :
    getter.eval calls f value =
      if getter.rejected f value then invalidApplication f.input else
        if (assigned f value).scan.position ≤ f.input.scan.position ∨
            calls.validBody (assigned f value).scan ≠ true then invalidApplication f.input
        else assigned f value := by
  simp only [Getter.eval, getter_updated]

theorem getter_success {calls : Calls} {f : Frame} {value : FullResult}
    (accepted : (getter.eval calls f value).scan.position ≠ 0) :
    getter.rejected f value = false ∧
    f.input.scan.position < (assigned f value).scan.position ∧
    calls.validBody (assigned f value).scan = true ∧
    getter.eval calls f value = assigned f value := by
  rw [getter_denotation] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i target
    rw [ite_eq_right target]
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i valid
      exact ⟨Bool.eq_false_iff.mpr target, Nat.lt_of_not_ge (not_or.mp valid).1,
        Classical.byContradiction (not_or.mp valid).2, ite_eq_right valid⟩

def called (calls : Calls) (f : Frame) (id : ProcedureCallNative.Identity) (after : Nat) : ApplicationScan :=
  let body := calls.procedure id after
  {body with
    scan := bodyToken f.text.bytes body.scan (.symbol ";")
    allowProcedureCalls := f.input.allowProcedureCalls
    acquiresProtected := true}

theorem procedure_updated (calls : Calls) (f : Frame) (id : ProcedureCallNative.Identity) (after : Nat) :
    procedure.updated calls f id after = called calls f id after := rfl

theorem procedure_denotation (calls : Calls) (f : Frame) (id : ProcedureCallNative.Identity) (after : Nat) :
    procedure.eval calls f id after =
      if (called calls f id after).scan.position ≤ f.input.scan.position then invalidApplication f.input
      else called calls f id after := rfl

theorem procedure_success {calls : Calls} {f : Frame} {id after}
    (accepted : (procedure.eval calls f id after).scan.position ≠ 0) :
    f.input.scan.position < (called calls f id after).scan.position ∧
    procedure.eval calls f id after = called calls f id after := by
  rw [procedure_denotation] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i advanced
    exact ⟨Nat.lt_of_not_ge advanced, ite_eq_right advanced⟩

/-- Each fallthrough reason is the corresponding original guard. In
particular an assignment-shaped statement never enters the procedure ELSIF. -/
inductive Fallthrough (calls : Calls) (f : Frame) : Prop
  | disabled (guard : f.enabled = false)
  | noTarget (guard : f.enabled = true) (assignment : f.rhs ≠ 0)
      (scalar : f.scalar = 0) (flag : f.flag = 0)
  | noGetter (guard : f.enabled = true) (assignment : f.rhs ≠ 0)
      (target : f.scalar ≠ 0 ∨ f.flag ≠ 0) (missing : (calls.getter f.rhs f.kind).after = 0)
  | noCalls (guard : f.enabled = true) (assignment : f.rhs = 0) (permission : f.input.allowProcedureCalls = false)
  | noProcedure (guard : f.enabled = true) (assignment : f.rhs = 0) (permission : f.input.allowProcedureCalls = true)
      (missing : ProcedureCallNative.resolver.eval f.text f.ctx f.catalog f.procedures f.input.scan.position = none)
  | ordinaryProcedure (guard : f.enabled = true) (assignment : f.rhs = 0) (permission : f.input.allowProcedureCalls = true)
      (id : ProcedureCallNative.Identity) (after : Nat)
      (resolved : ProcedureCallNative.resolver.eval f.text f.ctx f.catalog f.procedures f.input.scan.position = some (id, after))
      (ordinary : acquiring f.catalog id = false)

theorem Fallthrough.attempt {calls f} (source : Fallthrough calls f) (body : Body) :
    body.attempt calls f = none := by
  cases source <;> simp_all [Body.attempt]

inductive Trace (calls : Calls) (f : Frame) : ApplicationScan → Prop
  | fallback (source : Fallthrough calls f) : Trace calls f (copyBody f.input calls.basic)
  | getter (guard : f.enabled = true) (assignment : f.rhs ≠ 0)
      (target : f.scalar ≠ 0 ∨ f.flag ≠ 0) (present : (calls.getter f.rhs f.kind).after ≠ 0) :
      Trace calls f (getter.eval calls f (calls.getter f.rhs f.kind))
  | procedure (guard : f.enabled = true) (assignment : f.rhs = 0) (permission : f.input.allowProcedureCalls = true)
      (id : ProcedureCallNative.Identity) (after : Nat)
      (resolved : ProcedureCallNative.resolver.eval f.text f.ctx f.catalog f.procedures f.input.scan.position = some (id, after))
      (acquired : acquiring f.catalog id = true) :
      Trace calls f (procedure.eval calls f id after)

attribute [local irreducible] Getter.eval Procedure.eval ProcedureCallNative.Resolver.eval

/-- Complete branch correspondence, on every represented invocation and
callback result, including each failure and ordinary fallback. -/
theorem trace (calls : Calls) (f : Frame) : Trace calls f (implementation.eval calls f) := by
  unfold Body.eval Body.attempt
  by_cases enabled : f.enabled = true
  · rw [ite_eq_left enabled]
    by_cases assignment : f.rhs ≠ 0
    · rw [ite_eq_left assignment]
      by_cases target : f.scalar ≠ 0 ∨ f.flag ≠ 0
      · rw [ite_eq_left target]
        by_cases present : (calls.getter f.rhs f.kind).after ≠ 0
        · rw [ite_eq_left present]
          exact .getter enabled assignment target present
        · rw [ite_eq_right present]
          exact .fallback (.noGetter enabled assignment target (Classical.byContradiction present))
      · rw [ite_eq_right target]
        exact .fallback (.noTarget enabled assignment (Classical.byContradiction (not_or.mp target).1) (Classical.byContradiction (not_or.mp target).2))
    · rw [ite_eq_right assignment]
      have noAssignment := Classical.byContradiction assignment
      by_cases permission : f.input.allowProcedureCalls = true
      · rw [ite_eq_left permission]
        cases found : ProcedureCallNative.resolver.eval f.text f.ctx f.catalog f.procedures f.input.scan.position with
        | none => exact .fallback (.noProcedure enabled noAssignment permission found)
        | some head =>
          obtain ⟨id, after⟩ := head
          simp only [Option.bind_some]
          by_cases acquired : acquiring f.catalog id = true
          · rw [ite_eq_left acquired]
            exact .procedure enabled noAssignment permission id after found acquired
          · rw [ite_eq_right acquired]
            exact .fallback (.ordinaryProcedure enabled noAssignment permission id after found (Bool.eq_false_iff.mpr acquired))
      · rw [ite_eq_right permission]
        exact .fallback (.noCalls enabled noAssignment (Bool.eq_false_iff.mpr permission))
  · rw [ite_eq_right enabled]
    exact .fallback (.disabled (Bool.eq_false_iff.mpr enabled))

theorem Trace.evaluation {calls f result} (source : Trace calls f result) :
    implementation.eval calls f = result := by
  cases source with
  | fallback absent => rw [Body.eval, absent.attempt]; rfl
  | getter guard assignment target present =>
    unfold Body.eval Body.attempt
    rw [ite_eq_left guard, ite_eq_left assignment, ite_eq_left target, ite_eq_left present]
    rfl
  | procedure guard assignment permission id after resolved acquired =>
    unfold Body.eval Body.attempt
    rw [ite_eq_left guard, ite_eq_right (not_not_intro assignment), ite_eq_left permission, resolved]
    simp only [Option.bind_some, acquired, ↓reduceIte, Option.getD_some, implementation]

theorem trace_iff {calls f result} : Trace calls f result ↔ implementation.eval calls f = result :=
  ⟨Trace.evaluation, fun equal => equal ▸ trace calls f⟩

theorem permission (calls : Calls) (f : Frame) :
    (implementation.eval calls f).allowProcedureCalls = f.input.allowProcedureCalls := by
  have source := trace calls f
  generalize implementation.eval calls f = result at source ⊢
  cases source with
  | fallback => rfl
  | getter =>
    rw [getter_denotation]
    split
    · rfl
    · split <;> rfl
  | procedure =>
    rw [procedure_denotation]
    split <;> rfl

theorem disabled (body : Body) (calls : Calls) (f : Frame) (guard : f.enabled = false) :
    body.eval calls f = body.fallback.eval calls f := by
  simp only [Body.eval, Body.attempt, guard, Bool.false_eq_true, ↓reduceIte, Option.getD_none]

end Silver.Packages.ProtectedObjects.ApplicationBasic
