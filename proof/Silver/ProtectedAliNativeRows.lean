module

public import Silver.ProtectedAliNativeGroups

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Tag (word)
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {u : Job} {m : Bool} {d : Data} {base : Cells} {doc : Document} {exports : Exports}

def registeredData (m : Bool) (doc : Document) (base : Cells) : Data :=
  {current m doc base doc.groups with hasInstance := registered doc}

def finalData (m : Bool) (doc : Document) (base : Cells) : Data :=
  {registeredData m doc base with phase := .finished}

theorem instance_row (sizes : Capacities u) (h : d.phase = .graph) (first : d.hasInstance = false) :
    line u m d (instanceRow u) = some (boundary {d with hasInstance := true}) := by
  have tag : consume u m (atField d .gg 1) (word .singleton) = some (atField d .instance 2) := by rfl
  have field (w : Bytes) : consume u m (atField d .instance 2) w =
      if !d.hasInstance && matchBytes (capture w) (objectName u) then some (atField d .instance 3)
      else none := by rfl
  have priority : consume u m (atField d .instance 3) (word .defaultPriority) =
      some (atField {d with hasInstance := true} .instance 4) := by rfl
  simp only [line, instanceRow, List.foldlM_cons, graph_start h, tag, field, first,
    Bool.not_false, hit sizes.singleton, Bool.and_self, ↓reduceIte, priority,
    Option.bind_eq_bind, Option.bind_some]
  rfl

theorem marker_row (h : d.phase = .graph) :
    line u m d endMarker = some (boundary {d with phase := .finished}) := by
  have tag : consume u m (atField d .gg 1) (word .finish) = some (atField d .marker 2) := by rfl
  simp only [line, endMarker, List.foldlM_cons, graph_start h, tag, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem graph_stays (inv : Inventory u m doc) (names : Identities u) (sizes : Capacities u)
    (bound : Receipt.SourceBound u.analysis exports.receipt) (source : LockSource u exports)
    (members : doc.groups ⊆ exports.groups) (clean : Fresh u m base) :
    Stays u m .graph (released m base doc) (graphRows u doc) (registeredData m doc base) := by
  have groups := groups_stay names sizes bound source clean doc (front := []) members inv.rows inv.once
  rw [current_empty, List.nil_append] at groups
  unfold graphRows
  apply groups.append
  unfold registeredData
  cases registered doc
  · exact .nil rfl
  · exact .cons rfl (instance_row sizes rfl rfl) (.nil rfl)

theorem rows_run {final phaseOne} (printed : Emitted u m doc final phaseOne)
    (names : Identities u) (sizes : Capacities u)
    (bound : Receipt.SourceBound u.analysis exports.receipt) (source : LockSource u exports)
    (members : doc.groups ⊆ exports.groups) (clean : Fresh u m base) :
    ∃ rows, Layout final rows ∧ Runs u m (initial base) rows (finalData m doc base) := by
  obtain ⟨h, g, header, graph, layout⟩ := printed.output
  have before := (header_stays sizes base printed.inventory).decorate header note_header
  have after := (graph_stays printed.inventory names sizes bound source members clean).decorate graph note_graph
  exact ⟨_, layout, ((before.append (.cons (version_row base printed.version) .nil)).append after).append
    (.cons (marker_row rfl) .nil)⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
