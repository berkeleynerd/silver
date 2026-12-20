module

public import Silver.LocalInputTools

@[expose] public section

namespace Silver.LocalInput.Tools

variable {Job : Type}

/-- A witness for the consistency of the external premises. Read the
original text back from each job, issue every schema once, use the finite
discharge derivation, and keep the original job itself as artifact. This
construction makes no claim about physical report formats or tool timing. -/
def modelTools (ctx : Context Job) : Operations Job Job where
  parse := fun unit n => (∃ reading : Reading ctx (ctx.original unit), unit = reading.job) ∧ n = 1
  generate := fun unit output n => ∃ reading : Reading ctx (ctx.original unit),
    output.indexed = reading.program.checks.zipIdx ∧ n = 1
  eliminated := fun _ _ _ => False
  prove := fun _ output n => Semantics.DischargeSteps (obligations output.checks) true n
  verifyFixedLibrary := fun _ n => n = 1
  build := fun unit artifact n => artifact = unit ∧ n = 1
  execute := fun unit env events result => ∃ p, ctx.decode (ctx.original unit) = some p ∧
    CheckedExecution p env events result

theorem model_contract (ctx : Context Job) : Contract ctx (modelTools ctx) where
  parseCompletes := by
    intro text reading
    refine ⟨1, ?_, rfl⟩
    rw [reading.original]
    exact ⟨reading, rfl⟩
  parseFaithful := fun _ _ parsed => parsed.1
  generationCompletes := by
    intro unit n parsed
    obtain ⟨reading, _⟩ := parsed.1
    exact ⟨⟨reading.program.checks.zipIdx⟩, 1, reading, rfl, rfl⟩
  generationFaithful := by
    intro text reading output n generated
    change ∃ other : Reading ctx (ctx.original reading.job),
      output.indexed = other.program.checks.zipIdx ∧ n = 1 at generated
    rw [reading.original] at generated
    obtain ⟨other, indexed, _⟩ := generated
    rw [other.unique reading] at indexed
    constructor
    · intro check index present
      rw [indexed] at present
      exact ⟨check, List.mk_mem_zipIdx_iff_getElem?.mp present, Predicate.Check.refines_refl _⟩
    · intro index schema found
      rw [indexed]
      exact .inr ⟨schema, List.mk_mem_zipIdx_iff_getElem?.mpr found, Predicate.Check.refines_refl _⟩
  boundedProofCompletes := by
    intro unit output n _ checked
    obtain ⟨steps, _, ran⟩ := checked.terminates
    exact ⟨steps, ran⟩
  fixedLibraryProofCompletes := fun _ _ _ => ⟨1, rfl⟩
  buildCompletes := fun unit _ _ => ⟨unit, 1, rfl, rfl⟩
  compilationPreserves := by
    intro text reading artifact n built env events result executed
    obtain ⟨rfl, _⟩ := built
    obtain ⟨other, same, checked⟩ := executed
    rw [reading.original, reading.selected] at same
    cases Option.some.inj same
    exact checked
  compilationRealizes := by
    intro text reading artifact n built env events result checked
    obtain ⟨rfl, _⟩ := built
    exact ⟨reading.program, by rw [reading.original]; exact reading.selected, checked⟩

end Silver.LocalInput.Tools
