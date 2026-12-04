module

public import Silver.ScalarInitializerMainDeclarationAgreement
public import Silver.ScalarInitializerMainSelectedBody

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed

/-- Agreement of the anchored body reader on the original Main file. -/
abbrev MainBlockAgreement (file : OriginalFile) : Prop :=
  ∀ {start info env after code other}, BlockAt file start info env after code →
    BlockAt file start info env after other → code = other

theorem mainBlockAgreement (file : OriginalFile) : MainBlockAgreement file :=
  fun one two => BlockAt.unique one two

/-- Two readings of this Main agree on the optional argument, every
declaration and local routine, the exact body, and both ordered check lists.
Their store computations and effects then agree on every raw invocation. -/
theorem SelectedBody.agree_of_bodies {file info header arguments before library start after}
    (locals : Ordinary.LocalBodyAgreement file) (blocks : MainBlockAgreement file)
    (one two : SelectedBody file info header arguments before library start after) : one = two := by
  obtain ⟨o, f, r, i, b, c, declarations, source, checked, _⟩ := one
  obtain ⟨o', f', r', i', b', c', declarations', source', checked', _⟩ := two
  obtain ⟨rfl, rfl, rfl, equal⟩ := declarations.agree_of_bodies locals declarations'
  cases Option.some.inj equal
  cases blocks source source'
  cases congrArg Statements.CheckResult.obligations (Option.some.inj (checked.symm.trans checked'))
  rfl

theorem SelectedBody.agree {file info header arguments before library start after}
    (one two : SelectedBody file info header arguments before library start after) : one = two :=
  one.agree_of_bodies (Ordinary.localBodyAgreement file) (mainBlockAgreement file) two

end Silver.ScalarFunctions.Initializers.MainPhysical
