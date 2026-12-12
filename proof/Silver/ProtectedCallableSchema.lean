module

public import Silver.ScalarExpressionFunctionPackageMixedPrefix

@[expose] public section

namespace Silver.Packages
open ScalarFunctions (Frame)

private theorem fits_components {components ordinary : StateSchema} {frame : Frame}
    (fits : StateSchema.Fits (components ++ ordinary) frame) : components.Fits frame :=
  fun declaration member => fits declaration (List.mem_append_left _ member)

/-- A call whose writes stay in the component schema preserves every later
ordinary cell. The returned frame is the original call's actual result. -/
private theorem append_fits {components ordinary : StateSchema} {effects : Effects}
    {before after : Frame} (valid : StateSchema.Valid (components ++ ordinary))
    (covered : effects.CoveredBy components)
    (incoming : StateSchema.Fits (components ++ ordinary) before)
    (returned : components.Fits after) (writes : ChangesOnly effects.writes before after) :
    StateSchema.Fits (components ++ ordinary) after := by
  have parts := List.pairwise_append.mp (by
    simpa only [List.map_append] using valid.1 :
      ((components.map StateDeclaration.cell) ++ (ordinary.map StateDeclaration.cell)).Nodup)
  intro declaration member
  rcases List.mem_append.mp member with component | added
  · exact returned declaration component
  · have untouched : declaration.cell ∉ effects.writes := by
      intro written
      exact parts.2.2 declaration.cell (covered declaration.cell (Or.inr written)) declaration.cell
        (List.mem_map.mpr ⟨declaration, added, rfl⟩) rfl
    rw [writes declaration.cell untouched]
    exact incoming declaration (List.mem_append_right _ added)

/-- The installed procedure keeps its exact dispatch function, summary and
all legal worlds and inputs when ordinary state is appended. -/
theorem ProcedureEntry.Valid.append_ordinary {entry : ProcedureEntry} {components ordinary : StateSchema}
    (prior : entry.Valid components) (valid : StateSchema.Valid (components ++ ordinary))
    (covered : entry.effects.CoveredBy components) : entry.Valid (components ++ ordinary) := by
  refine ⟨?_, prior.writes, prior.localOn⟩
  intro world permitted globals fitting inputs arguments
  obtain ⟨out, result, ran, returned, outputs⟩ :=
    prior.sound world permitted globals (fits_components fitting) inputs arguments
  exact ⟨out, result, ran,
    append_fits valid covered fitting returned (prior.writes world globals inputs out result ran), outputs⟩

/-- Coverage is required for every installed entry, including any entry
outside the metadata's completed range. The physical library history supplies
this fact; a bounded procedure-slot relation alone does not. -/
theorem RoutineLibrary.ValidProcedures.append_ordinary {library : RoutineLibrary}
    {components ordinary : StateSchema} (prior : library.ValidProcedures components)
    (valid : StateSchema.Valid (components ++ ordinary))
    (covered : ∀ identity entry, library.procedureAt identity = some entry →
      entry.effects.CoveredBy components) : library.ValidProcedures (components ++ ordinary) := by
  intro identity entry selected
  exact (prior identity entry selected).append_ordinary valid (covered identity entry selected)

/-- The exact shared environment remains typed on the extended store. Its
existing effect contract protects the added cells without rebuilding either
the function table or the procedure table. -/
theorem SharedEnvironment.Typed.append_ordinary {environment : SharedEnvironment}
    {earlier : EffectEnvironment} {components ordinary : StateSchema}
    (prior : environment.Typed components) (effects : environment.RespectsEffects earlier)
    (valid : StateSchema.Valid (components ++ ordinary))
    (covered : ∀ identity routine, lookupRoutine earlier identity = some routine →
      routine.effects.CoveredBy components) : environment.Typed (components ++ ordinary) := by
  constructor
  · intro identity signature selected globals fitting inputs arguments
    exact prior.functions identity signature selected globals (fits_components fitting) inputs arguments
  · intro identity signature selected world permitted globals fitting inputs arguments
    have checked := prior.procedures identity signature selected world permitted globals
      (fits_components fitting) inputs arguments
    have mapped : (lookupRoutine earlier identity).map RoutineEffects.signature = some (.procedure signature) := by
      rw [effects.1] at selected
      by_cases zero : identity = 0
      · simp only [lookupRoutine, zero, ite_true] at selected
        contradiction
      · simpa only [lookupRoutine, zero, ite_false, List.getElem?_map] using selected
    obtain ⟨routine, found, _⟩ := Option.map_eq_some_iff.mp mapped
    exact ⟨append_fits valid (covered identity routine found) fitting checked.1
      (effects.2 identity routine found world globals inputs), checked.2⟩

end Silver.Packages

namespace Silver.ScalarFunctions.ExpressionFunctions
open Packages

/-- Changing only the schema proposition retains the same scalar prefix.
Every fitting extended store also fits the component schema. -/
theorem Prefix.Valid.of_fits_imp {p : Prefix} {components full : StateSchema}
    (prior : p.Valid components)
    (restrict : ∀ frame, full.Fits frame → components.Fits frame) : p.Valid full := by
  refine ⟨prior.localBodies, ?_, prior.localIndependent, ?_⟩
  · intro function member frame fitting allowed
    exact prior.packageBodies function member frame (restrict frame fitting) allowed
  · intro function member left right leftFit rightFit inputs arguments same
    exact prior.packageLocalOn function member left right (restrict left leftFit) (restrict right rightFit)
      inputs arguments same

/-- The equality relates the same function bodies and library dispatch on
each fitting store; no replacement executable is introduced. -/
theorem Prefix.RunsIn.of_fits_imp {p : Prefix} {library : RoutineLibrary} {components full : StateSchema}
    (prior : p.RunsIn components library)
    (restrict : ∀ frame, full.Fits frame → components.Fits frame) : p.RunsIn full library := by
  intro index function selected frame fitting inputs arguments
  exact prior index function selected frame (restrict frame fitting) inputs arguments

theorem Prefix.Valid.append_ordinary {p : Prefix} {components ordinary : StateSchema}
    (prior : p.Valid components) : p.Valid (components ++ ordinary) :=
  prior.of_fits_imp (fun _ fitting declaration member =>
    fitting declaration (List.mem_append_left _ member))

theorem Prefix.RunsIn.append_ordinary {p : Prefix} {library : RoutineLibrary} {components ordinary : StateSchema}
    (prior : p.RunsIn components library) : p.RunsIn (components ++ ordinary) library :=
  prior.of_fits_imp (fun _ fitting declaration member =>
    fitting declaration (List.mem_append_left _ member))

end Silver.ScalarFunctions.ExpressionFunctions
