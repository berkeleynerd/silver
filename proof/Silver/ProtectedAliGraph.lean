module

public import Silver.ProtectedAliEdges

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
open Driver (Job)
open Packages.ProtectedObjects.Locking
open Tag (word)

/-- The successful row updates in Read_Unit, recorded before projecting
the packed Boolean arrays. A direct row that passes End_Line contains
exactly Expected distinct targets and every Resolve succeeded. The row
therefore has Edges < Expected at each target and never repeats a set bit. -/
structure Graph where
  direct : List (Symbol × List Symbol) := []
  locks : List Symbol := []
  hasInstance : Bool := false
  finished : Bool := false

def Graph.seen (s : Graph) := s.direct.map Prod.fst

def Graph.add (s : Graph) (owner : Symbol) (targets : List Symbol) : Graph :=
  {s with direct := s.direct ++ [(owner, targets)]}

def Graph.lock (s : Graph) (owner : Symbol) : Graph := {s with locks := s.locks ++ [owner]}

inductive OwnerCheck | belongs | fresh | seen | unlocked
inductive CountCheck | next | exactCount

def OwnerCheck.test (unit : Job) (main : Bool) (s : Graph) (owner : Symbol)
    (prior : List Symbol) : OwnerCheck → Prop
  | .belongs => owner ∈ owners unit main
  | .fresh => owner ∉ s.seen
  | .seen => owner ∈ s.seen
  | .unlocked => owner ∉ prior ∧ owner ∉ s.locks

def CountCheck.test (edges expected : Nat) : CountCheck → Prop
  | .next => edges < expected
  | .exactCount => expected = edges

/-- The edge loop tests the *previous* count and target set at every
retained occurrence. End_Line tests equality only after the last edge. -/
def targetLoop (unit : Job) (main : Bool) (owner : Symbol) (n : Nat)
    (seen : List Symbol) : List Symbol → Prop
  | [] => CountCheck.test seen.length n .exactCount
  | t :: rest => CountCheck.test seen.length n .next ∧ t ∉ seen ∧
      permitted unit main owner t ∧ targetLoop unit main owner n (seen ++ [t]) rest

private theorem all_targets {unit main owner n seen targets}
    (once : (seen ++ targets : List Symbol).Nodup)
    (edges : ∀ t ∈ targets, permitted unit main owner t)
    (count : seen.length + targets.length = n) :
    targetLoop unit main owner n seen targets := by
  induction targets generalizing seen with
  | nil => exact count.symm
  | cons t rest ih =>
    have fresh : t ∉ seen := by
      intro old
      exact (List.nodup_append.mp once).2.2 _ old _ (.head _) rfl
    rw [List.length_cons] at count
    refine ⟨show seen.length < n by omega, fresh, edges _ (.head _), ?_⟩
    apply ih
    · rw [List.append_assoc, List.singleton_append]; exact once
    · exact fun _ h => edges _ (.tail _ h)
    · rw [List.length_append, List.length_singleton]; omega

def directOK (unit : Job) (main : Bool) (s : Graph)
    (owner : Symbol) (n : Nat) (targets : List Symbol) : Prop :=
  OwnerCheck.test unit main s owner [] .belongs ∧ OwnerCheck.test unit main s owner [] .fresh ∧
    (callFree unit owner → n = 0) ∧ targetLoop unit main owner n [] targets

def lockOK (unit : Job) (main : Bool) (prior : List Symbol) (s : Graph)
    (owner target : Symbol) (obj : Bytes) : Prop :=
  OwnerCheck.test unit main s owner prior .belongs ∧ OwnerCheck.test unit main s owner prior .seen ∧
  OwnerCheck.test unit main s owner prior .unlocked ∧
  matchesWord obj (objectName unit) = true ∧
  ∃ who id, owner = .caller who ∧ target = .caller (.routine id) ∧
    holds unit.analysis.packageInfo (.routine id) = true ∧ sourceEdge unit who id

open scoped Classical in
def readDirect (unit : Job) (main : Bool) (s : Graph) : Line → Option Graph
  | owner :: count :: words => do
    let who ← resolve unit owner
    let n ← number count
    let targets ← words.mapM (resolve unit)
    if directOK unit main s who n targets then some (s.add who targets) else none
  | _ => none

open scoped Classical in
def readLock (unit : Job) (main : Bool) (prior : List Symbol) (s : Graph) : Line → Option Graph
  | [owner, obj, target] => do
    let who ← resolve unit owner
    let id ← resolve unit target
    if lockOK unit main prior s who id obj then some (s.lock who) else none
  | _ => none

def readInstance (unit : Job) (s : Graph) : Line → Option Graph
  | [obj, priority] =>
    if !s.hasInstance && matchesWord obj (objectName unit) && decide (priority = word .defaultPriority)
    then some {s with hasInstance := true} else none
  | _ => none

def step (unit : Job) (main : Bool) (prior : List Symbol) (s : Graph) : Line → Option Graph
  | tag :: kind :: rest =>
    if s.finished ∨ tag ≠ word .graph then none
    else if kind = word .direct then readDirect unit main s rest
    else if kind = word .locking then readLock unit main prior s rest
    else if kind = word .singleton then readInstance unit s rest
    else if kind = word .finish ∧ rest = [] then some {s with finished := true}
    else none
  | _ => none

def lockOwner (g : Group) : Option Symbol := if g.locking.isSome then some g.owner else none

def prefixGraph (groups : List Group) : Graph :=
  {direct := groups.map (fun g => (g.owner, g.targets)), locks := groups.filterMap lockOwner}

theorem prefix_seen (groups : List Group) :
    (prefixGraph groups).seen = groups.map Group.owner := by
  unfold Graph.seen prefixGraph
  rw [List.map_map]
  rfl

theorem prefix_lock {groups : List Group} {owner : Symbol} :
    owner ∈ (prefixGraph groups).locks ↔ ∃ g ∈ groups, g.owner = owner ∧ g.locking.isSome = true := by
  change owner ∈ groups.filterMap lockOwner ↔ _
  rw [List.mem_filterMap]
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  cases found : g.locking.isSome <;> simp [lockOwner, found]

variable {unit : Job} {exports : Exports} {main : Bool} {prior : List Symbol} {g : Group}

theorem direct_step (row : DirectSet unit main g) (names : Identities unit) (sizes : Capacities unit)
    (bound : Receipt.SourceBound unit.analysis exports.receipt) (member : g ∈ exports.groups)
    {front : List Group} (fresh : g.owner ∉ front.map Group.owner) :
    step unit main prior (prefixGraph front) (directRow unit g) =
      some ((prefixGraph front).add g.owner g.targets) := by
  have accepted : directOK unit main (prefixGraph front) g.owner g.targets.length g.targets :=
    ⟨row.owner, by rw [OwnerCheck.test, prefix_seen]; exact fresh, row.zero member bound,
      all_targets row.distinct (row.permitted member bound) (Nat.zero_add _)⟩
  have size := Nat.le_trans (row.distinct.length_le_of_subset row.active) sizes.size
  simp only [step, directRow, show (prefixGraph front).finished = false from rfl, Bool.false_eq_true,
    ne_eq, not_true_eq_false, or_self, ↓reduceIte, readDirect, names.resolve sizes (owner_active row.owner),
    row.canonical.number size, names.targets sizes row.active, Option.bind_eq_bind, Option.bind_some,
    accepted]

theorem lock_step (row : DirectSet unit main g) (names : Identities unit)
    (sizes : Capacities unit) (source : LockSource unit exports) (member : g ∈ exports.groups)
    {front : List Group} (fresh : g.owner ∉ front.map Group.owner) (first : g.owner ∉ prior)
    {id} (mark : g.locking = some id) :
    let current := (prefixGraph front).add g.owner g.targets
    step unit main prior current (lockRow unit g.owner id) = some (current.lock g.owner) := by
  let current := (prefixGraph front).add g.owner g.targets
  obtain ⟨who, owner, action, allowed⟩ := row.representative member sizes source mark
  have unseen : g.owner ∉ current.locks := by
    intro repeated
    obtain ⟨k, present, same, _⟩ := prefix_lock.mp repeated
    exact fresh (List.mem_map.mpr ⟨k, present, same⟩)
  have known : g.owner ∈ current.seen := by simp [current, Graph.add, Graph.seen]
  have accepted : lockOK unit main prior current g.owner (.caller (.routine id)) (objectName unit) :=
    ⟨row.owner, known, ⟨first, unseen⟩, matches_self sizes.singleton, who, id, owner, rfl, action, allowed⟩
  have target := (row.locking.represents id mark).2.1
  change step unit main prior current _ = some (current.lock _)
  simp only [step, lockRow, show current.finished = false from rfl, Bool.false_eq_true,
    ne_eq, not_true_eq_false, or_self, ↓reduceIte, show word .locking ≠ word .direct by decide,
    readLock, names.resolve sizes (owner_active row.owner), names.resolve sizes target, Option.bind_eq_bind,
    Option.bind_some, accepted]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
