module

public import Silver.ProtectedToolSafety

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Packages.ProtectedObjects.Locking PackageBindings ApplicationAdmission

/-- Active ordinals of the two indexed ALIs, extended by false outside the
array domains. Closed Main-local procedures only have runtime targets. -/
structure Receipt where
  completeUnits : Bool
  calls : Caller → Nat → Bool
  locks : Caller → Bool
  runtimeCalls : Caller → Names.Operation → Bool
  localRuntimeCalls : Nat → Names.Operation → Bool
  modelChecked : Bool
  modelCeiling : Bool

namespace Receipt

def RuntimeBound (analysis : AnalysisResult) (r : Receipt) : Prop :=
  let info := analysis.packageInfo
  (∀ caller op, r.runtimeCalls caller op = true →
    match caller with
    | .main => analysis.mainOwnDirectUses.get op = true
    | .routine owner =>
      info.protectedRoutineCount < owner ∧ owner ≤ info.routines.length ∧
      (info.routineAt owner).kind = .procedure ∧ op ≠ .argument ∧
      (info.routineAt owner).effectSummary.directUses.get op = true) ∧
  (∀ id op, r.localRuntimeCalls id op = true → 0 < id ∧ id ≤ analysis.mainProcedures.items.length ∧
    op ≠ .argument ∧ (ProcedureBindings.signature analysis.mainProcedures id).effects.directUses.get op = true)

/-- Normal form of Source_Bound. Direct selects the actual row of each
owner. A locking row need name only one target on the singleton. -/
structure SourceBound (analysis : AnalysisResult) (r : Receipt) : Prop where
  calls : ∀ caller id, r.calls caller id = true →
    id ≤ analysis.packageInfo.routines.length ∧ Direct analysis.packageInfo caller id ∧
    (∀ owner, caller = .routine owner → analysis.packageInfo.protectedRoutineCount < owner ∧ id < owner)
  runtime : RuntimeBound analysis r
  locks : ∀ caller, r.locks caller = true →
    ∃ id, Direct analysis.packageInfo caller id ∧ holds analysis.packageInfo (.routine id) = true ∧
      (∀ owner, caller = .routine owner → analysis.packageInfo.protectedRoutineCount < owner)

def earlier (info : Metadata) (caller : Caller) (id : Nat) : Prop :=
  match caller with
  | .main => id ≤ info.routines.length
  | .routine owner => id < owner

/-- The inductive closure is over *retained* ALI calls. The strict bound is
the From_Routine variant. Main starts with the whole active routine table. -/
inductive Reaches (info : Metadata) (r : Receipt) : Caller → Prop
  | locked {caller} : r.locks caller = true → Reaches info r caller
  | via {caller id} : 0 < id →
      earlier info caller id →
      r.calls caller id = true → Reaches info r (.routine id) → Reaches info r caller

theorem reaches_iff {info r caller} :
    Reaches info r caller ↔ r.locks caller = true ∨
      ∃ id, 0 < id ∧ earlier info caller id ∧
        r.calls caller id = true ∧ Reaches info r (.routine id) := by
  constructor
  · intro reached
    cases reached with
    | locked mark => exact .inl mark
    | @via _ id positive bound call tail => exact .inr ⟨id, positive, bound, call, tail⟩
  · rintro (mark | ⟨_, positive, bound, call, tail⟩)
    · exact .locked mark
    · exact .via positive bound call tail

/-- The five disjuncts rejecting an unresolved native assessment, in
source order. Each constructor has both a meaning and a source rendering. -/
inductive Guard | units | source | model | agrees | acquired

def Guard.accepted (analysis : AnalysisResult) (r : Receipt) : Guard → Prop
  | .units => r.completeUnits = true
  | .source => SourceBound analysis r
  | .model => r.modelChecked = true
  | .agrees => Reaches analysis.packageInfo r .main ↔ r.modelCeiling = true
  | .acquired => r.modelCeiling = true → analysis.packageInfo.mainAcquiresProtected = true

def guards : List Guard := [.units, .source, .model, .agrees, .acquired]

def resolved (analysis : AnalysisResult) (r : Receipt) : Prop :=
  ∀ guard ∈ guards, guard.accepted analysis r

theorem resolved_iff (analysis : AnalysisResult) (r : Receipt) :
    resolved analysis r ↔ r.completeUnits = true ∧ SourceBound analysis r ∧ r.modelChecked = true ∧
      (Reaches analysis.packageInfo r .main ↔ r.modelCeiling = true) ∧
      (r.modelCeiling = true → analysis.packageInfo.mainAcquiresProtected = true) := by
  simp [resolved, guards, Guard.accepted]

/-- Unresolved, Not_Required and Required correspond to none, some false
and some true. The model work order is an independent channel. -/
def assessment (analysis : AnalysisResult) (r : Receipt) : Option Bool := by
  classical
  exact if resolved analysis r then some r.modelCeiling else none

/-- External ALI/Why translation obligations. They speak about the
producer's own retained targets, complete phase-one/final evidence and its
independent Why work order. Neither assessment success nor the source
analyzer's acquisition flag occurs in these assumptions. -/
structure Producer (analysis : AnalysisResult) (r : Receipt) : Prop where
  units : r.completeUnits = true
  direct : ∀ caller id, r.calls caller id = true → Direct analysis.packageInfo caller id
  locking : ∀ caller, r.locks caller = true →
    ∃ id, Direct analysis.packageInfo caller id ∧ holds analysis.packageInfo (.routine id) = true
  runtime : RuntimeBound analysis r
  checked : r.modelChecked = true
  why : Reaches analysis.packageInfo r .main ↔ r.modelCeiling = true

def acquisition (info : Metadata) : Caller → Bool
  | .main => info.mainAcquiresProtected
  | .routine owner => (info.routineAt owner).acquiresProtected

/-- A separate, purely source-side scanner property. It is needed to show
that the native extra guard cannot reject an authentic positive receipt.
All obligations and their discharge below are independent of this guard. -/
def ScanClosure (info : Metadata) (edge : Caller → Nat → Prop) : Prop :=
  ∀ caller id, edge caller id →
    (holds info (.routine id) = true ∨ (info.routineAt id).acquiresProtected = true) →
    acquisition info caller = true

/-- The ALI representative is a written protected call. Retained edges
leading to a lock are actual wrapper invocations. This refinement excludes
extra edges in the coarse read-effect masks from the scanner obligation. -/
structure Written (info : Metadata) (r : Receipt) (edge : Caller → Nat → Prop) : Prop where
  lock : ∀ caller, r.locks caller = true → ∃ id, edge caller id ∧ holds info (.routine id) = true
  via : ∀ caller id, r.calls caller id = true → Reaches info r (.routine id) → edge caller id

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

theorem source_bound (reading : Reading ctx sources) {r : Receipt}
    (producer : Producer (ctx.answer sources reading.represented) r) :
    SourceBound (ctx.answer sources reading.represented) r := by
  have ordinary {caller id} (edge : Direct reading.metadata caller id) :
      ∀ owner, caller = .routine owner → reading.metadata.protectedRoutineCount < owner := by
    rintro owner rfl
    have free := (direct_invariant reading.metadata_complete edge).2.2.1
    exact Nat.lt_of_not_ge (fun inside =>
      Bool.noConfusion (free.symm.trans (decide_eq_true (And.intro edge.1 inside))))
  refine ⟨?_, producer.runtime, ?_⟩
  · intro caller id retained
    have edge := producer.direct caller id retained
    obtain ⟨_, bound, _, earlier⟩ := direct_invariant reading.metadata_complete edge
    rw [completeMetadata_count reading.metadata_complete] at bound
    exact ⟨bound, edge, fun owner same => ⟨ordinary edge owner same, earlier owner same⟩⟩
  · intro caller retained
    obtain ⟨id, edge, locked⟩ := producer.locking caller retained
    exact ⟨id, edge, locked, ordinary edge⟩

theorem propagated {info r edge} (written : Written info r edge)
    (scanner : ScanClosure info edge) {caller}
    (reached : Reaches info r caller) : acquisition info caller = true := by
  induction reached with
  | locked mark =>
    obtain ⟨id, present, locked⟩ := written.lock _ mark
    exact scanner _ id present (.inl locked)
  | via _ _ call tail ih => exact scanner _ _ (written.via _ _ call tail) (.inr ih)

/-- Even a producer-selected aggregated Main check is backed by a particular
potential acquisition whose proof does not depend on any producer pruning. -/
theorem covered (reading : Reading ctx sources) {r : Receipt}
    (producer : Producer (ctx.answer sources reading.represented) r)
    (required : r.modelCeiling = true) :
    ∃ caller id, Direct reading.metadata caller id ∧ holds reading.metadata (.routine id) = true ∧
      Duty.acquire reading.metadata.protectedObject caller id ∈ duties reading.metadata ∧
      Duty.Valid reading (.acquire reading.metadata.protectedObject caller id) := by
  have reached := producer.why.mpr required
  have retained {caller} (path : Reaches reading.metadata r caller) : ∃ c, r.locks c = true := by
    induction path with
    | locked mark => exact ⟨_, mark⟩
    | via _ _ _ _ ih => exact ih
  obtain ⟨caller, mark⟩ := retained reached
  obtain ⟨id, edge, locked⟩ := producer.locking caller mark
  exact ⟨caller, id, edge, locked, (complete reading).2.2 _ (.acquire edge locked)⟩

theorem assessment_iff (reading : Reading ctx sources) {r : Receipt}
    (producer : Producer (ctx.answer sources reading.represented) r) :
    assessment (ctx.answer sources reading.represented) r = some r.modelCeiling ↔
      (r.modelCeiling = true → reading.metadata.mainAcquiresProtected = true) := by
  classical
  simp only [assessment, resolved_iff, producer.units, source_bound reading producer, producer.checked,
    producer.why, iff_self, true_and, Reading.metadata]
  split <;> simp_all

theorem assessed (reading : Reading ctx sources) {r : Receipt}
    (producer : Producer (ctx.answer sources reading.represented) r)
    {edge} (written : Written reading.metadata r edge) (scanner : ScanClosure reading.metadata edge) :
    assessment (ctx.answer sources reading.represented) r = some r.modelCeiling :=
  (assessment_iff reading producer).mpr (fun required => propagated written scanner (producer.why.mpr required))

end Receipt
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
