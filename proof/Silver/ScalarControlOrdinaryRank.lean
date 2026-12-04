module

public import Silver.ScalarControlOrdinaryExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate ApplicationPackages

/-- The second components of the seven original Subprogram_Variant clauses.
The first component is the remaining source length. -/
def Routine.nativeRank : Routine → Nat
  | .loopBody | .conditional | .alternative => 1
  | .statement => 2
  | .tailModel _ | .read _ => 3
  | .tail _ => 4

structure Invocation where
  routine : Routine
  scope : Scope
  before : ApplicationScan

def Invocation.weight (site : Invocation) (file : OriginalFile) : Nat :=
  5 * (file.prefixBytes.length + 1 - site.before.scan.position) + site.routine.nativeRank

theorem Invocation.progress {file : OriginalFile} {parent child : Invocation}
    (advanced : parent.before.scan.position < child.before.scan.position)
    (bound : child.before.scan.position ≤ file.prefixBytes.length + 1) :
    child.weight file < parent.weight file := by
  have small : child.routine.nativeRank ≤ 4 := by cases child.routine <;> simp [Routine.nativeRank]
  unfold Invocation.weight
  omega

theorem Invocation.stage {file : OriginalFile} {parent child : Invocation}
    (cursor : child.before.scan.position = parent.before.scan.position)
    (rank : child.routine.nativeRank < parent.routine.nativeRank) : child.weight file < parent.weight file := by
  simp only [Invocation.weight, cursor]
  omega

noncomputable def OriginalBody.nativeRead {file} (p : OriginalBody file) (site : Invocation) : ApplicationScan :=
  p.transition (fun routine scope before =>
    let child : Invocation := ⟨routine, scope, before⟩
    if child.weight file < site.weight file then p.nativeRead child else Basic.invalid before)
    site.routine site.scope site.before
termination_by site.weight file

def below (file : OriginalFile) (site : Invocation) (run : Invocation → ApplicationScan) : BodyReader :=
  fun routine scope before =>
    let child : Invocation := ⟨routine, scope, before⟩
    if child.weight file < site.weight file then run child else Basic.invalid before

theorem OriginalBody.nativeRead_eq {file} (p : OriginalBody file) (site : Invocation) :
    p.nativeRead site = p.transition (below file site p.nativeRead) site.routine site.scope site.before := by
  rw [OriginalBody.nativeRead]
  rfl

theorem OriginalBody.native_result {file} (p : OriginalBody file) (site : Invocation)
    (place : p.Local site.scope) (entry : p.Entry site.scope site.before)
    (selected : site.routine.Selected site.scope site.before) (accepted : (p.nativeRead site).scan.position ≠ 0) :
    Result p site.routine site.scope site.before (p.nativeRead site) := by
  rw [p.nativeRead_eq] at accepted ⊢
  have prior : p.SoundCalls (below file site p.nativeRead) := by
    intro routine scope before frame legal choice success
    let child : Invocation := ⟨routine, scope, before⟩
    by_cases smaller : child.weight file < site.weight file
    · have same : below file site p.nativeRead routine scope before = p.nativeRead child := ite_eq_left smaller
      rw [same] at success ⊢
      exact p.native_result child frame legal choice success
    · have rejected : below file site p.nativeRead routine scope before = Basic.invalid before := ite_eq_right smaller
      rw [rejected] at success
      exact False.elim (success rfl)
  exact p.transition_sound prior site.routine site.scope site.before place entry selected accepted
termination_by site.weight file

def Routine.bodyCall (stop : BodyStop) (required : Bool) : Routine := if required then .read stop else .tail stop

/-- A disabled native Require_One selects Body_Tail. Both original ordinary
entries call Basic_Body with its default permission, and can return their
actual scans without a caller-supplied unfolding depth. -/
noncomputable def OriginalBody.ordinary_scan {file} (p : OriginalBody file) (scope : Scope)
    (before : ApplicationScan) (stop : BodyStop) (required : Bool) : ApplicationScan :=
  p.nativeRead ⟨.bodyCall stop required, scope, before⟩

theorem OriginalBody.ordinary_scan_reading {file} (p : OriginalBody file) {scope before stop required}
    (place : p.Local scope) (entry : p.Entry scope before) (enabled : before.allowProcedureCalls = true)
    (accepted : (p.ordinary_scan scope before stop required).scan.position ≠ 0) :
    let out := p.ordinary_scan scope before stop required
    p.Reading scope before.allowProcedureCalls before out ∧ p.Entry scope out ∧ out.allowProcedureCalls = true ∧
      before.scan.position ≤ out.scan.position ∧ (required = true → before.scan.position < out.scan.position) := by
  cases required with
  | false =>
    have result := p.native_result ⟨.tail stop, scope, before⟩ place entry trivial accepted
    exact ⟨result.original, result.returned.entry place entry, result.returned.flag.trans enabled,
      result.returned.forward, fun h => Bool.noConfusion h⟩
  | true =>
    have result := p.native_result ⟨.read stop, scope, before⟩ place entry trivial accepted
    exact ⟨result.original, result.returned.entry place entry, result.returned.flag.trans enabled,
      result.returned.forward, fun _ => result.advanced rfl⟩

theorem OriginalBody.ordinary_scan_source {file} (p : OriginalBody file) {scope before stop required}
    (place : p.Local scope) (entry : p.Entry scope before) (enabled : before.allowProcedureCalls = true)
    (accepted : (p.ordinary_scan scope before stop required).scan.position ≠ 0) :
    let out := p.ordinary_scan scope before stop required
    p.Decode scope before out ∧ p.Entry scope out ∧ out.allowProcedureCalls = true ∧
      before.scan.position ≤ out.scan.position ∧ (required = true → before.scan.position < out.scan.position) := by
  obtain ⟨reading, rest⟩ := p.ordinary_scan_reading place entry enabled accepted
  exact ⟨OriginalBody.Reading.decode reading, rest⟩

theorem OriginalBody.ordinary_tail {file} (p : OriginalBody file) {scope before stop}
    (place : p.Local scope) (entry : p.Entry scope before) (enabled : before.allowProcedureCalls = true)
    (accepted : (p.ordinary_scan scope before stop false).scan.position ≠ 0) :
    let out := p.ordinary_scan scope before stop false
    p.Decode scope before out ∧ p.Entry scope out ∧ out.allowProcedureCalls = true ∧ before.scan.position ≤ out.scan.position := by
  obtain ⟨block, next, flag, advanced, _⟩ := p.ordinary_scan_source place entry enabled accepted
  exact ⟨block, next, flag, advanced⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
