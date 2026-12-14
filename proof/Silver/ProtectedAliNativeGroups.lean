module

public import Silver.ProtectedAliNativeHeader
public import Silver.ProtectedAliNativeTargets

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Tag (word)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {u : Job} {m : Bool} {s t : Symbol} {d : Data} {g : Group} {exports : Exports}

/-- Every successful target updates the native target set and increments
the count. Only the applicable packed cell is written, immediately. -/
theorem target_rows (names : Identities u) (sizes : Capacities u) {seen rest : List Symbol}
    {field count : Nat} (ge : 4 ≤ field) (once : (seen ++ rest).Nodup)
    (active : rest ⊆ symbols u) (sites : ∀ t ∈ rest, Site u m s t)
    (permittedTargets : ∀ t ∈ rest, permitted u m s t) (total : seen.length + rest.length = count) :
    ((rest.map (externalName u)).foldlM (consume u m) (directCursor d s seen count field)).bind
      endLine.run = some (boundary (progress d s (seen ++ rest))) := by
  induction rest generalizing seen field with
  | nil =>
    rw [List.length_nil, Nat.add_zero] at total
    rw [List.append_nil]
    change endLine.run (directCursor d s seen count field) = _
    have ne : field ≠ 0 := by omega
    simp only [endLine_eq, directCursor, atField, ne, ↓reduceIte, checkLine, ge, total,
      and_self, decide_true]
    rfl
  | cons t rest ih =>
    have fresh : t ∉ seen := by
      intro old
      exact (List.nodup_append.mp once).2.2 _ old _ (.head _) rfl
    rw [List.length_cons] at total
    have room : seen.length < count := by omega
    rw [List.map_cons, List.foldlM_cons, direct_target ge room fresh (sites _ (.head _))
      (permittedTargets _ (.head _)) (names.resolve sizes (active (.head _)))]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have next : 4 ≤ increment field := Nat.le_trans ge (increment_mono field)
    have distinct : ((seen ++ [t]) ++ rest).Nodup := by
      rw [List.append_assoc, List.singleton_append]; exact once
    rw [ih next distinct (fun _ h => active (.tail _ h)) (fun _ h => sites _ (.tail _ h))
      (fun _ h => permittedTargets _ (.tail _ h)) (by rw [List.length_append, List.length_singleton]; omega),
      List.append_assoc, List.singleton_append]

theorem direct_row (names : Identities u) (sizes : Capacities u)
    (bound : Receipt.SourceBound u.analysis exports.receipt)
    (h : d.phase = .graph) (fresh : g.owner ∉ d.seen)
    (row : DirectSet u m g) (member : g ∈ exports.groups) :
    line u m d (directRow u g) = some (boundary (progress d g.owner g.targets)) := by
  have tag : consume u m (atField d .gg 1) (word .direct) = some (atField d .direct 2) := by rfl
  have size := Nat.le_trans (row.distinct.length_le_of_subset row.active) sizes.size
  simp only [line, directRow, List.foldlM_cons, graph_start h, tag, Option.bind_eq_bind,
    Option.bind_some, owner_direct names sizes row.owner fresh, direct_count row.canonical size (row.zero member bound)]
  exact target_rows names sizes (seen := []) (by decide) row.distinct row.active row.sites
    (row.permitted member bound) (Nat.zero_add _)

def locked (d : Data) (who : Caller) : Data :=
  {owning d (.caller who) with bits := d.bits.write .locks who, locked := true}

theorem lock_row (names : Identities u) (sizes : Capacities u) (h : d.phase = .graph)
    {who : Caller} {id : Nat} (owner : Symbol.caller who ∈ owners u m) (seen : .caller who ∈ d.seen)
    (unlocked : d.bits .locks who = false) (active : Symbol.caller (.routine id) ∈ symbols u)
    (action : holds u.analysis.packageInfo (.routine id) = true) (edge : sourceEdge u who id) :
    line u m d (lockRow u (.caller who) id) = some (boundary (locked d who)) := by
  let ownerData := owning d (.caller who)
  have tag : consume u m (atField d .gg 1) (word .locking) = some (atField d .locking 2) := by rfl
  have obj : consume u m (atField ownerData .locking 3) (objectName u) =
      some (atField ownerData .locking 4) := by
    have test (w : Bytes) : consume u m (atField ownerData .locking 3) w =
        if matchBytes (capture w) (objectName u) then some (atField ownerData .locking 4)
        else none := by rfl
    rw [test, hit sizes.singleton]
    rfl
  let target := externalName u (.caller (.routine id))
  let e : Input := ⟨u, m, capture target⟩
  let p := atField ownerData .locking 5
  have mark : consume u m (atField ownerData .locking 4) target = some (atField (locked d who) .locking 5) := by
    change ((resolver.run u (capture target)).bind (fun t => lockTarget.run e p (.caller who) t)) = _
    have resolved : resolver.run u (capture target) = some (.caller (.routine id)) :=
      (resolve_capture u target).trans (names.resolve sizes active)
    rw [resolved, Option.bind_some]
    change (if 5 = 5 ∧ holds u.analysis.packageInfo (.routine id) = true ∧ sourceTest.run u who id = true then
      some (atField (locked d who) .locking 5) else none) = _
    exact ite_eq_left ⟨rfl, action, source_pass edge⟩
  simp only [line, lockRow, List.foldlM_cons, graph_start h, tag, Option.bind_eq_bind, Option.bind_some,
    owner_lock names sizes owner seen unlocked]
  change (([objectName u, target]).foldlM (consume u m) (atField ownerData .locking 3)).bind _ = _
  simp only [List.foldlM_cons, obj, mark, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- The native receipt on entry is retained. Seen_Owners is specific to
the current unit. Locks and the other three arrays span both units. -/
def current (m : Bool) (doc : Document) (base : Cells) (front : List Group) : Data :=
  {released m base doc with
    owner := front.getLast?.map Group.owner
    seen := front.map Group.owner
    bits := base.includeGraph (prefixGraph front)
    locked := !(prefixGraph front).locks.isEmpty}

theorem current_empty (m doc base) : current m doc base [] = released m base doc := by
  have init : prefixGraph [] = {} := by rfl
  simp only [current, init, include_empty]
  rfl

theorem current_next {doc : Document} {base : Cells} {front : List Group} {g : Group}
    (m : Bool) (none : g.locking = Option.none) :
    progress (current m doc base front) g.owner g.targets = current m doc base (front ++ [g]) := by
  have same : prefixGraph (front ++ [g]) = (prefixGraph front).add g.owner g.targets := by
    simp [prefixGraph, Graph.add, lockOwner, none]
  simp only [progress, disclosed, owning, current, include_direct, same, List.map_append,
    List.map_cons, List.map_nil, List.getLast?_concat, Option.map_some]
  rfl

theorem current_locked {doc : Document} {base : Cells} {front : List Group} {g : Group}
    {who : Caller} {id : Nat} (m : Bool) (owner : g.owner = .caller who) (found : g.locking = some id) :
    locked (progress (current m doc base front) g.owner g.targets) who =
      current m doc base (front ++ [g]) := by
  have same : prefixGraph (front ++ [g]) = ((prefixGraph front).add g.owner g.targets).lock (.caller who) := by
    simp [prefixGraph, Graph.add, Graph.lock, lockOwner, found, owner]
  simp only [locked, progress, disclosed, owning, current, include_direct, include_lock, same, owner,
    List.map_append, List.map_cons, List.map_nil, List.getLast?_concat, Option.map_some]
  have on : (!((prefixGraph front).add (.caller who) g.targets |>.lock (.caller who)).locks.isEmpty) = true := by
    simp [Graph.lock]
  rw [on]

def Fresh (u : Job) (m : Bool) (a : Cells) : Prop :=
  ∀ who, Symbol.caller who ∈ owners u m → a .locks who = false

theorem group_stays (names : Identities u) (sizes : Capacities u)
    (bound : Receipt.SourceBound u.analysis exports.receipt) (source : LockSource u exports)
    {base : Cells} (clean : Fresh u m base) (doc : Document) {front : List Group}
    (fresh : g.owner ∉ front.map Group.owner) (row : DirectSet u m g) (member : g ∈ exports.groups) :
    Stays u m .graph (current m doc base front) (groupRows u g) (current m doc base (front ++ [g])) := by
  let d := current m doc base front
  let e := progress d g.owner g.targets
  have direct : line u m d (directRow u g) = some (boundary e) := direct_row names sizes bound rfl fresh row member
  unfold groupRows
  cases mark : g.locking with
  | none =>
    have after := current_next (doc := doc) (base := base) (front := front) m mark
    rw [← after]
    exact .cons rfl direct (.nil rfl)
  | some id =>
    obtain ⟨who, owner, action, allowed⟩ := row.representative member sizes source mark
    have active : Symbol.caller who ∈ owners u m := owner ▸ row.owner
    have seen : .caller who ∈ e.seen := by simp [e, progress, disclosed, owner]
    have before : Symbol.caller who ∉ (prefixGraph front).locks := by
      intro repeated
      obtain ⟨g', present, same, _⟩ := prefix_lock.mp repeated
      exact fresh (List.mem_map.mpr ⟨g', present, same.trans owner.symm⟩)
    have unlocked : e.bits .locks who = false := by
      change ((base.includeGraph (prefixGraph front)).add g.owner g.targets) .locks who = false
      simp only [Cells.add, Column.key, Bool.or_false, Cells.includeGraph, clean who active, Bool.false_or]
      exact decide_eq_false before
    have markStep := lock_row names sizes (d := e) rfl active seen unlocked
      (row.locking.represents _ mark).2.1 action allowed
    have after := current_locked (doc := doc) (base := base) (front := front) m owner mark
    rw [← after]
    have exactRow : line u m e (lockRow u g.owner id) = some (boundary (locked e who)) := by
      rw [owner]; exact markStep
    exact .cons rfl direct (.cons rfl exactRow (.nil rfl))

theorem groups_stay (names : Identities u) (sizes : Capacities u)
    (bound : Receipt.SourceBound u.analysis exports.receipt) (source : LockSource u exports)
    {base : Cells} (clean : Fresh u m base) (doc : Document) {front rows : List Group}
    (members : rows ⊆ exports.groups) (groups : ∀ g ∈ rows, DirectSet u m g)
    (once : ((front ++ rows).map Group.owner).Nodup) :
    Stays u m .graph (current m doc base front) (rows.flatMap (groupRows u)) (current m doc base (front ++ rows)) := by
  induction rows generalizing front with
  | nil => rw [List.append_nil]; exact .nil rfl
  | cons g rest ih =>
    have fresh : g.owner ∉ front.map Group.owner := by
      intro repeated
      rw [List.map_append] at once
      exact (List.nodup_append.mp once).2.2 _ repeated _ (by simp) rfl
    have next : (((front ++ [g]) ++ rest).map Group.owner).Nodup := by
      rw [List.append_assoc, List.singleton_append]; exact once
    have first := group_stays names sizes bound source clean doc fresh (groups g (.head _)) (members (.head _))
    have tail := ih (fun _ h => members (.tail _ h)) (fun _ h => groups _ (.tail _ h)) next
    rw [List.append_assoc, List.singleton_append] at tail
    exact first.append tail

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
