module

public import Silver.ProtectedToolPipeline

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected

/-- A mathematical implementation with every occurrence present in source
order, no eliminations and an actual derivation of the finite discharge
judgment. The artifact is the original job. This is a consistency witness
for the external proof and compilation relations, with no physical ALI,
solver, report-format or compiler identification claim. -/
def modelTools (ctx : Context) (host : Driver.Host) : Tools Driver.Job where
  parse := fun unit n => (∃ reading : Reading ctx unit.sources, unit = Driver.job host reading) ∧ n = 1
  generate := fun unit output n => ∃ reading : Reading ctx unit.sources,
    output = ⟨reading.checks.zipIdx, duties unit.analysis.packageInfo⟩ ∧ n = 1
  eliminated := fun _ _ _ => False
  prove := fun unit output n => Semantics.DischargeSteps (output.obligations unit) true n
  verifyFixedLibrary := fun unit n => n = unit.libraries.length
  build := fun unit artifact n => artifact = unit ∧ n = 1
  execute := fun unit environment result => ∃ reading : Reading ctx unit.sources, result = reading.observe environment

theorem model_contract (ctx : Context) (host : Driver.Host) : Contract ctx host (modelTools ctx host) where
  parseCompletes := fun reading => ⟨1, ⟨reading, rfl⟩, rfl⟩
  parseFaithful := fun _ _ parsed => parsed.1
  generationCompletes := by
    intro unit n parsed
    obtain ⟨reading, _⟩ := parsed.1
    exact ⟨_, 1, reading, rfl, rfl⟩
  generationFaithful := by
    intro sources reading output n generated
    obtain ⟨other, rfl, _⟩ := generated
    have agreement := (reading.observations other).1
    refine ⟨?_, ?_, fun _ => Iff.rfl⟩
    · intro check i selected
      exact ⟨check, by rw [agreement]; exact List.mk_mem_zipIdx_iff_getElem?.mp selected,
        Predicate.Check.refines_refl _⟩
    · intro i schema selected
      rw [agreement] at selected
      exact .inr ⟨schema, List.mk_mem_zipIdx_iff_getElem?.mpr selected, Predicate.Check.refines_refl _⟩
  boundedProofCompletes := by
    intro unit output n _ checked
    obtain ⟨steps, _, ran⟩ := checked.finished.2
    exact ⟨steps, ran⟩
  fixedLibraryProofCompletes := fun unit _ _ => ⟨unit.libraries.length, rfl⟩
  buildCompletes := fun unit _ _ => ⟨unit, 1, rfl, rfl⟩
  compilationPreserves := by
    intro sources reading artifact n built environment result executed
    obtain ⟨rfl, _⟩ := built
    obtain ⟨other, same⟩ := executed
    exact same.trans ((other.observations reading).2.2 environment)
  compilationRealizes := by
    intro sources reading artifact n built environment
    obtain ⟨rfl, _⟩ := built
    exact ⟨reading, rfl⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
