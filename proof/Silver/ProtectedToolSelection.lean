module

public import Silver.ProtectedCurrentSafety

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open ApplicationAdmission Packages.ProtectedObjects PackageBindings

/-- This is the branch in Compile. A spelling inside trivia or inside a
different identifier cannot assert the flag. -/
def mode (analysis : AnalysisResult) : Bool :=
  analysis.accepted && decide (analysis.packageInfo.protectedObject.first ≠ 0)

def text (sources : ApplicationUnits.Bundle) : Text :=
  ⟨1, sources.pool.take sources.used⟩

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

def Declared (reading : Reading ctx sources) : Prop :=
  ∃ witness, reading.program.specificationHistory.origin = .declared witness

theorem header (reading : Reading ctx sources) :
    protectedHeaderValid (text sources) reading.metadata = true := by
  have valid := completeMetadata_valid reading.metadata_complete
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  exact valid.2.2.2.1

theorem owner_present (reading : Reading ctx sources) :
    reading.metadata.protectedObject.first ≠ 0 ↔ reading.metadata.protectedObject ≠ {} := by
  constructor
  · intro positive absent
    exact positive (congrArg NameSpan.first absent)
  · intro present
    have valid := header reading
    simp only [protectedHeaderValid, Bool.and_eq_true, and_assoc, present, decide_false, Bool.false_or] at valid
    have name := valid.1
    simp only [validName, Bool.and_eq_true, decide_eq_true_eq] at name
    exact Nat.ne_of_gt name.1.2.2.2.1

/-- The result after Main and the original accepted declaration are linked by
the same owner field through both package readers. The witness includes the
specification cursor, selected keyword, member loop and component loop. -/
theorem selected_iff (reading : Reading ctx sources) :
    mode (ctx.answer sources reading.represented) = true ↔ Declared reading := by
  obtain ⟨table⟩ := reading.action_table
  simp only [mode, reading.accepted, Bool.true_and, decide_eq_true_eq]
  change reading.metadata.protectedObject.first ≠ 0 ↔ _
  rw [owner_present, table.owner]
  constructor
  · intro present
    cases origin : reading.program.specificationHistory.origin with
    | ordinary absent _ => exact False.elim (present absent)
    | declared witness => exact ⟨witness, origin⟩
  · rintro ⟨witness, _⟩
    have same := congrArg Specification.CellHistory.Fields.owner witness.preserved
    have owner := ((Specification.read_post _ _ _ _).2.2 witness.accepted).2.2.2.1
    exact fun absent => owner (same.symm.trans absent)

theorem selected_owner (reading : Reading ctx sources)
    (selected : mode (ctx.answer sources reading.represented) = true) :
    validName (text sources) reading.metadata.protectedObject = true ∧
    inUnit reading.metadata.protectedObject (sources.units .packageSpecification) = true ∧
    hasMainDeclaration (text sources) reading.metadata = true := by
  have accepted := reading.accepted
  have present : reading.metadata.protectedObject ≠ {} := (owner_present reading).mp (by
    simpa only [Reading.metadata, mode, accepted, Bool.true_and, decide_eq_true_eq] using selected)
  have valid := header reading
  simp only [protectedHeaderValid, Bool.and_eq_true, and_assoc, present, decide_false, Bool.false_or] at valid
  have identified : reading.metadata.units = sources.units ∧
      (reading.metadata.protectedObject ≠ {} → hasMainDeclaration (text sources) reading.metadata = true) := by
    unfold Reading.metadata
    rw [Context.answer, Native.analyzeBody_meaning] at accepted ⊢
    simp only [Context.locals, ApplicationNative.Locals.set_get_same] at accepted ⊢
    have post := analyzeApplication_post reading.represented accepted
    exact ⟨post.2.1, post.2.2.1⟩
  exact ⟨valid.1, identified.1 ▸ valid.2.1, identified.2 present⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
