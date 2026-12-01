module

public import Silver.ScalarCallReachedBooleanLeaves
public import Silver.ScalarInitializerSourceScalar

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open Occurrence Occurrence.Mixed Compose Predicate PackageBindings

/-- Boolean_Initializer_After receives the normalized declaring mask in the
body context. Its ordinary input policy supplies a second, empty name mask. -/
theorem initializer_context (state : ParserState) {first after : Nat} (positive : 0 < first)
    (ordered : first < after) :
    initializationContext state first after = booleanInitializerContext state first after := by
  simp only [initializationContext, positive, ordered, and_self, ↓reduceIte]
  rfl

/-- The physical no-call leaf tests the *head* of a qualified reference
before using Boolean_Atom_After. This remains observable when a raw valid
frame has an imported Boolean with a masked package prefix. -/
theorem masked_flag (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (p : Nat)
    (masked : let r := QualifiedNames.read file.prefixBytes p
      let h : NameSpan := if r.qualifierFirst = 0 then ⟨r.first, r.after⟩ else ⟨r.qualifierFirst, r.qualifierAfter⟩
      sameName file.text h ⟨ctx.maskFirst, ctx.maskAfter⟩ = true) :
    flagKind file ctx catalog ⟨0, 0⟩ p = .missing := by
  unfold flagKind
  dsimp only at masked ⊢
  rw [ite_eq_left (Or.inr (Or.inr masked))]

end Silver.ScalarFunctions.Initializers.PackageNoCalls
