module

public import Silver.ScalarWorkerPolicyOperands

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)
open StaticTasks.Graph.Native (check)
open StaticTasks.Graph (graphTag)

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

def MarkerArgs (n : Names) (k : Shared) (xs : List String) : Prop :=
  if k = .synchronized then ∃ ys, xs = "3" :: ys ∧ ys.Perm (objects n)
  else xs = k.operands n

def Listed (n : Names) (m : Bool) : Event → Prop
  | .scope => True
  | .marker k xs => m = false ∧ MarkerArgs n k xs
  | .owned e stage xs _ => (m = true → e = .root) ∧ Arguments n m e xs stage

variable {n : Names} {m : Bool}

private theorem marker_checked (sizes : Widths n) (k : Shared) (xs : List String)
    (written : MarkerArgs n k xs) :
    2 ≤ xs.length ∧ Small xs ∧ (Event.marker k xs).valid n false = true := by
  unfold MarkerArgs at written
  split at written
  · subst k
    obtain ⟨ys, rfl, perm⟩ := written
    have len : ys.length = 3 := perm.length_eq
    refine ⟨by simp [len], ?_, by simp [Event.valid, perm_checked perm]⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | member
    · decide
    · exact sizes.objects_small _ (perm.mem_iff.mp member)
  · rename_i ne
    subst xs
    refine ⟨?_, ?_, ?_⟩
    · cases k <;> simp [Shared.operands, objects]
    · cases k <;> first | contradiction |
        simp [Small, Shared.operands, sizes.singleton, sizes.entry] <;> decide
    · simp [Event.valid, ne]

private theorem tail_checked (sizes : Widths n) (e : Entity) (xs : List String)
    (written : Arguments n m e xs .globals) :
    StaticTasks.Graph.Entries.done (e.kind m).toList
      (if e.computes n.first then some n.base.entryName.toList else none)
      (StaticTasks.Graph.Entries.progress (ownerLine n m e .globals xs)) = true := by
  obtain ⟨_, rest, position, trailer⟩ := written
  change StaticTasks.Graph.Entries.done _ _
    (((xs.map String.toList).drop 2).foldl StaticTasks.Graph.Entries.feed .needKind) = true
  rw [position, StaticTasks.Graph.Entries.tail_exact]
  refine ⟨⟨?_, rfl⟩, ?_, trailer⟩
  · cases e <;> cases m <;> decide
  · split
    · simpa only [StaticTasks.Graph.Entries.room, Option.mem_def, Option.some.injEq,
        forall_eq', String.length_toList] using sizes.entry
    · intro field hit
      contradiction

private theorem canonical_step {env : Env} {kind : Bytes} {args : Line} {event : Event}
    (tag : check kind (Ali.Tag.word .finish) = false)
    (decoded : decode env.names env.source.main kind args
       (StaticTasks.Graph.Entries.progress (graphTag.toList :: kind :: args)) = some event)
    (hash release : Bytes) (acc : List Event) :
    StaticTasks.Graph.Native.canonical (dispatch.run env) (.graph hash release [], acc) (graphTag.toList :: kind :: args) =
      some (.graph hash release [], event :: acc) := by
  simp only [StaticTasks.Graph.Native.canonical, dispatch, row, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    show check graphTag.toList graphTag.toList = true by rfl, tag, decoded,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]

variable {env : Env}

theorem Encoding.step {line event}
    (written : Encoding env.names env.source.main line event)
    (listed : Listed env.names env.source.main event)
    (sizes : Widths env.names) (unique : Different env.names)
    (hash release : Bytes) (acc : List Event) :
    StaticTasks.Graph.Native.canonical (dispatch.run env) (.graph hash release [], acc) line =
      some (.graph hash release [], event :: acc) ∧ event.valid env.names env.source.main = true := by
  cases written with
  | scope => exact ⟨rfl,rfl⟩
  | marker k xs =>
    obtain ⟨library, args⟩ := listed
    obtain ⟨size, small, valid⟩ := marker_checked sizes k xs args
    have decodeRow := encoded_marker (n := env.names) (main := env.source.main) k xs size small
    exact ⟨canonical_step (allowed_marker k).1 (decodeRow _) hash release acc, library.symm ▸ valid⟩
  | owned e stage xs =>
    obtain ⟨owner, args⟩ := listed
    obtain ⟨active, size, small, checked⟩ := arguments_checked sizes args
    have decodeRow := encoded_owner e stage xs active size small sizes unique owner
    refine ⟨canonical_step (allowed_stage stage active).1 (decodeRow _) hash release acc, ?_⟩
    simp only [Event.valid, Bool.and_eq_true, checked, and_true]
    refine ⟨?_, ?_⟩
    · cases h : env.source.main
      · rfl
      · rw [owner h]; rfl
    · split
      · subst stage
        exact tail_checked sizes e xs args
      · rfl

/-- Physical graph rows may interleave owners and blank lines freely.
All nonblank rows carry the original name, tag and operands. -/
inductive Rows (n : Names) (m : Bool) : List Line → List Event → Prop
  | nil : Rows n m [] []
  | blank {lines events} : Rows n m lines events → Rows n m ([] :: lines) events
  | cons {line event lines events} : Encoding n m line event → Listed n m event →
      Rows n m lines events → Rows n m (line :: lines) (event :: events)

theorem Rows.scan {lines events}
    (written : Rows env.names env.source.main lines events)
    (sizes : Widths env.names) (unique : Different env.names)
    (hash release : Bytes) (acc : List Event) :
    lines.foldlM (StaticTasks.Graph.Native.canonical (dispatch.run env)) (.graph hash release [], acc) =
        some (.graph hash release [], events.reverse ++ acc) ∧
      ∀ event ∈ events, event.valid env.names env.source.main = true := by
  induction written generalizing acc with
  | nil => exact ⟨rfl, fun _ h => by contradiction⟩
  | blank _ ih => exact ih acc
  | cons encoded listed _ ih =>
    obtain ⟨step, valid⟩ := encoded.step listed sizes unique hash release acc
    rw [List.foldlM_cons, step, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ⟨(ih _).1, List.forall_mem_cons.mpr ⟨valid, (ih acc).2⟩⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
