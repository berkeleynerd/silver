module

public import Silver.ProtectedAliNativeIgnored

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Tag (word)
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {u : Job} {m : Bool} {s t : Symbol} {d : Data}

private theorem dispatch_local {e : Input} {p : Parser} (main : e.main = true)
    (shape : (∃ i, t = .fn i) ∨ (∃ i, t = .proc i))
    (admitted : localTest.run e.unit s t = true) :
    dispatch.run e p s t = some {p with data.bits := p.data.bits.add s [t]} := by
  rw [add_local _ _ _ shape]
  rcases shape with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp only [dispatch] <;>
    rw [main, admitted] <;> rfl

theorem dispatch_pass (p : Parser) (w : Bytes) (site : Site u m s t) (allowed : permitted u m s t) :
    dispatch.run ⟨u, m, capture w⟩ p s t = some {p with data.bits := p.data.bits.add s [t]} := by
  cases site with
  | @packageCall who id =>
    have valid := source_pass (unit := u) (who := who) (id := id) allowed
    rw [← add_one _ .calls (who, id) rfl]
    change (if sourceTest.run u who id then some {p with data.bits := p.data.bits.write .calls (who,id)} else none) = _
    rw [valid]
    rfl
  | @runtime who op =>
    rw [← add_one _ .runtime (who, op) rfl]
    rfl
  | @localRuntime id op =>
    rw [← add_one _ .localRuntime (id, op) rfl]
    rfl
  | mainFunction h => exact dispatch_local h (.inl ⟨_, rfl⟩) rfl
  | mainProcedure h => exact dispatch_local h (.inr ⟨_, rfl⟩) rfl
  | functionCall h order => exact dispatch_local h (.inl ⟨_, rfl⟩) (decide_eq_true order)
  | procedureFunction h order => exact dispatch_local h (.inl ⟨_, rfl⟩) (decide_eq_true order)
  | procedureCall h order => exact dispatch_local h (.inr ⟨_, rfl⟩) (decide_eq_true order)

def owning (d : Data) (s : Symbol) : Data := {d with owner := some s}

def disclosed (d : Data) (s : Symbol) : Data :=
  {owning d s with seen := d.seen ++ [s]}

def progress (d : Data) (s : Symbol) (seen : List Symbol) : Data :=
  {disclosed d s with bits := d.bits.add s seen}

def directCursor (d : Data) (s : Symbol) (seen : List Symbol) (count field : Nat) : Parser :=
  {atField (progress d s seen) .direct field with expected := count, edges := seen.length, targets := seen}

theorem owner_direct (names : Identities u) (sizes : Capacities u) (owner : s ∈ owners u m)
    (fresh : s ∉ d.seen) :
    consume u m (atField d .direct 2) (externalName u s) = some (atField (disclosed d s) .direct 3) := by
  have resolve := names.resolve sizes (owner_active owner)
  have valid := (owner_iff _ _ _).mpr owner
  change readOwner.run ⟨u, m, capture (externalName u s)⟩ (atField d .direct 3) = _
  simp only [readOwner, seqLine, seqAt, put, resolveItem, resolve_capture, resolve, check,
    Option.bind_some, Option.any_some, valid, ↓reduceIte, branch, arm, Fragment.wrap,
    isKind, atField, decide_true, requireAlso, fresh]
  rfl

theorem owner_lock (names : Identities u) (sizes : Capacities u) {who}
    (owner : Symbol.caller who ∈ owners u m) (seen : .caller who ∈ d.seen) (unlocked : d.bits .locks who = false) :
    consume u m (atField d .locking 2) (externalName u (.caller who)) =
      some (atField (owning d (.caller who)) .locking 3) := by
  have resolve := names.resolve sizes (owner_active owner)
  have valid := (owner_iff _ _ _).mpr owner
  change readOwner.run ⟨u, m, capture (externalName u (.caller who))⟩ (atField d .locking 3) = _
  simp only [readOwner, seqLine, seqAt, put, resolveItem, resolve_capture, resolve, check,
    Option.bind_some, Option.any_some, valid, ↓reduceIte, branch, arm, Fragment.wrap,
    isKind, atField, requireAlso, els, seen, unlocked]
  rfl

theorem direct_count {w n} (printed : Numeral w n) (fits : n ≤ unknown) (zero : callFree u s → n = 0) :
    consume u m (atField (disclosed d s) .direct 3) w = some (directCursor d s [] n 4) := by
  have ok := count_capture printed fits
  change countBlock.run ⟨u, m, capture w⟩ (atField (disclosed d s) .direct 4) = _
  simp only [countBlock, Fragment.wrap, seqAt, ok, Option.map_some, Option.bind_some,
    branch, arm, requireAlso, check, skip]
  rw [directCursor, progress, add_nil]
  cases s with
  | root => rw [zero trivial]; rfl
  | caller who =>
    cases who with
    | main => rfl
    | routine id =>
      by_cases h : id ≤ u.analysis.packageInfo.protectedRoutineCount
      · rw [zero h]
        simp only [atField, disclosed, owning, h]
        rfl
      · simp only [atField, disclosed, owning, h]
        rfl
  | _ => rfl

private theorem advance {field : Nat} (ge : 4 ≤ field) : 4 < increment field := by
  have : 4 < unknown + 8 := by decide
  unfold increment
  split <;> omega

theorem direct_target {seen : List Symbol} {count field : Nat} (ge : 4 ≤ field)
    (room : seen.length < count) (fresh : t ∉ seen) (site : Site u m s t)
    (allowed : permitted u m s t) (resolved : Ali.resolve u (externalName u t) = some t) :
    consume u m (directCursor d s seen count field) (externalName u t) =
      some (directCursor d s (seen ++ [t]) count (increment field)) := by
  have h := advance ge
  let q := directCursor d s seen count (increment field)
  let e : Input := ⟨u, m, capture (externalName u t)⟩
  have enter : consume u m (directCursor d s seen count field) (externalName u t) =
      targetBlock.run e q := by
    rw [consume_eq]
    have h1 : increment field ≠ 1 := by omega
    have h3 : increment field ≠ 3 := by omega
    have h4 : increment field ≠ 4 := by omega
    simp only [directCursor, atField, h1, ↓reduceIte, caseKind, edge, branch, elsif,
      Fragment.wrap, arm, both, fieldIs, h3, h4, els]
    rfl
  rw [enter]
  have next : targetBlock.run e q = directTarget.run e q s t := by
    change ((resolver.run u (capture (externalName u t))).bind
      fun x => (some s).bind fun y => if decide (Kind.direct = .locking) then
        lockTarget.run e q y x else directTarget.run e q y x) = _
    rw [resolve_capture, resolved]
    rfl
  rw [next]
  let after := {q with targets := seen ++ [t], edges := seen.length + 1}
  change (if decide (seen.length < count) && decide (t ∉ seen) then
    dispatch.run e after s t else none) = _
  rw [decide_eq_true room, decide_eq_true fresh]
  change dispatch.run ⟨u, m, capture (externalName u t)⟩ after s t = _
  rw [dispatch_pass _ _ site allowed]
  simp only [after, q, directCursor, progress, atField, add_append, List.length_append,
    List.length_singleton]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
