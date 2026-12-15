module

public import Silver.ProtectedMainExecution
public import Silver.ScalarInitializerMainDeclarationAgreement

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed

/-- Independent readings of the full Current Main agree on declarations,
the original executable block and both ordered obligation lists. -/
theorem FullSelectedBody.unique {w file info header arguments before library start after}
    (one two : FullSelectedBody w file info header arguments before library start after) : one = two := by
  obtain ⟨o, f, r, i, b, c, declarations, source, checked, _⟩ := one
  obtain ⟨o', f', r', i', b', c', declarations', source', checked', _⟩ := two
  obtain ⟨rfl, rfl, rfl, equal⟩ := declarations.agree_of_bodies (Ordinary.localBodyAgreement file) declarations'
  cases Option.some.inj equal
  cases source.unique source'
  cases congrArg Statements.CheckResult.obligations (Option.some.inj (checked.symm.trans checked'))
  rfl

end Silver.ScalarFunctions.Initializers.MainPhysical
