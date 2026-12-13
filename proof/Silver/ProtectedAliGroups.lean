module

public import Silver.ProtectedAliGraph

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
open Driver (Job)
open Tag (word)

variable {unit : Job} {exports : Exports} {main : Bool} {prior : List Symbol} {g : Group}

theorem group_step (row : DirectSet unit main g) (names : Identities unit) (sizes : Capacities unit)
    (bound : Receipt.SourceBound unit.analysis exports.receipt) (source : LockSource unit exports) (member : g ∈ exports.groups)
    {front : List Group} (fresh : g.owner ∉ front.map Group.owner) (first : g.owner ∉ prior) :
    (groupRows unit g).foldlM (step unit main prior) (prefixGraph front) =
      some (prefixGraph (front ++ [g])) := by
  have direct := direct_step (prior := prior) row names sizes bound member fresh
  cases mark : g.locking with
  | none =>
    simp only [groupRows, mark, Option.toList_none, List.map_nil, List.foldlM_cons,
      direct, Option.bind_eq_bind, Option.bind_some]
    simp [prefixGraph, Graph.add, lockOwner, mark]
  | some id =>
    have lock := lock_step row names sizes source member fresh first mark
    simp only [groupRows, mark, Option.toList_some, List.map_cons, List.map_nil, List.foldlM_cons,
      direct, Option.bind_eq_bind, Option.bind_some, lock]
    simp [prefixGraph, Graph.lock, Graph.add, lockOwner, mark]

theorem groups_step (names : Identities unit) (sizes : Capacities unit)
    (bound : Receipt.SourceBound unit.analysis exports.receipt) (source : LockSource unit exports)
    (separate : ∀ owner ∈ owners unit main, owner ∉ prior)
    {front groups : List Group} (members : groups ⊆ exports.groups)
    (rows : ∀ g ∈ groups, DirectSet unit main g)
    (once : ((front ++ groups).map Group.owner).Nodup) :
    (groups.flatMap (groupRows unit)).foldlM (step unit main prior) (prefixGraph front) =
      some (prefixGraph (front ++ groups)) := by
  induction groups generalizing front with
  | nil => rw [List.append_nil]; rfl
  | cons g rest ih =>
    have fresh : g.owner ∉ front.map Group.owner := by
      intro repeated
      rw [List.map_append] at once
      exact (List.nodup_append.mp once).2.2 _ repeated _ (by simp) rfl
    have row := rows g (.head _)
    rw [List.flatMap_cons, List.foldlM_append,
      group_step row names sizes bound source (members (.head _)) fresh (separate _ row.owner)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have next : (((front ++ [g]) ++ rest).map Group.owner).Nodup := by
      rw [List.append_assoc, List.singleton_append]; exact once
    rw [ih (fun _ h => members (.tail _ h)) (fun _ h => rows _ (.tail _ h)) next,
      List.append_assoc, List.singleton_append]

def finishedGraph (doc : Document) : Graph :=
  {prefixGraph doc.groups with hasInstance := registered doc, finished := true}

theorem read_instance (sizes : Capacities unit) (groups : List Group) :
    step unit main prior (prefixGraph groups) (instanceRow unit) =
      some {prefixGraph groups with hasInstance := true} := by
  simp [step, instanceRow, readInstance, prefixGraph, matches_self sizes.singleton,
    show word .singleton ≠ word .direct by decide, show word .singleton ≠ word .locking by decide]

theorem read_marker (s : Graph) (openGraph : s.finished = false) :
    step unit main prior s endMarker = some {s with finished := true} := by
  simp [step, endMarker, openGraph, show word .finish ≠ word .direct by decide,
    show word .finish ≠ word .locking by decide, show word .finish ≠ word .singleton by decide]

theorem Inventory.graph {doc : Document}
    (inv : Inventory unit main doc) (names : Identities unit) (sizes : Capacities unit)
    (bound : Receipt.SourceBound unit.analysis exports.receipt) (source : LockSource unit exports) (members : doc.groups ⊆ exports.groups)
    (separate : ∀ owner ∈ owners unit main, owner ∉ prior) :
    (graphRows unit doc ++ [endMarker]).foldlM (step unit main prior) {} =
      some (finishedGraph doc) := by
  have groups := groups_step names sizes bound source separate (front := []) members inv.rows inv.once
  change (doc.groups.flatMap (groupRows unit)).foldlM (step unit main prior) {} =
    some (prefixGraph doc.groups) at groups
  rw [graphRows, List.append_assoc, List.foldlM_append, groups]
  simp only [Option.bind_eq_bind, Option.bind_some]
  unfold finishedGraph
  cases registered doc with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.foldlM_cons,
      read_marker _ (show (prefixGraph doc.groups).finished = false from rfl)]
    rfl
  | true =>
    simp only [↓reduceIte, List.singleton_append, List.foldlM_cons,
      read_instance sizes, Option.bind_eq_bind, Option.bind_some]
    rw [read_marker _ (by rfl)]
    rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
