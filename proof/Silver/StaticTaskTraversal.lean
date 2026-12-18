module

public import Silver.StaticTaskNativeSource
public import Silver.StaticTaskInventory

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Native
open PackageBindings Reader
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools

/-- Record the actual input cursor before and after every completed task.
A caller cannot use a local name match to skip a failed closing delimiter.
It must consume the next iteration or finish at the unit footer. -/
inductive Traversal (periodic : Bool) (text : Source) (info : Metadata) :
    Nat → List NameSpan → List Worker → Prop
  | done {p} (closed : footer text p ⟨info.nameFirst, info.nameAfter⟩ = true) :
      Traversal periodic text info p [] []
  | step {p next d ds w ws}
      (task : loop.eval periodic text p info d = some (w, next))
      (reader : readBody periodic text p info d = some (w, next))
      (bound : Bound text info d w)
      (tail : Traversal periodic text info next ds ws) : Traversal periodic text info p (d :: ds) (w :: ws)

theorem traversal {periodic text info ds pos ws}
    (read : bodies periodic text info ds pos = some ws) :
    Traversal periodic text info pos ds ws := by
  induction ds generalizing pos ws with
  | nil =>
    simp only [bodies] at read
    split at read
    · cases read
      exact .done (by assumption)
    · contradiction
  | cons d ds ih =>
    simp only [bodies, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨⟨w, after⟩, head, rest, tail, rfl⟩ := read
    exact .step (by rwa [loop_eval]) head (readBody_sound head) (ih tail)

theorem accepted_rows {periodic text info ds pos} (present : completions text pos info ds periodic ≠ []) :
    let ws := completions text pos info ds periodic
    bodies periodic text info ds pos = some ws ∧ loop.run periodic text info ds pos = some ws ∧
      Traversal periodic text info pos ds ws := by
  dsimp only
  rw [run_eq]
  unfold completions at present ⊢
  split at present
  · contradiction
  rename_i allowed
  rw [ite_eq_right allowed]
  cases result : bodies periodic text info ds pos with
  | none => simp [result] at present
  | some ws => exact ⟨rfl, rfl, traversal result⟩

theorem inventory_traversal {ctx : Context} {sources : ApplicationUnits.Bundle}
    (a : Inventory ctx sources) :
    Traversal (Reader.selected sources) (sources.prefix .packageBody) a.original.completed.info
      a.original.completed.globals.position a.original.names a.original.workers :=
  (accepted_rows a.present).2.2

end Silver.Packages.ProtectedObjects.StaticTasks.Native
