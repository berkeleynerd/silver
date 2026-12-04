module

public import Silver.ScalarApplicationTailComposition
public import Silver.ScalarCallConditionalLocality
public import Silver.PackageEffectSummaries

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
open Packages

theorem Block.PackageShape.append {first rest : Block} (a : first.PackageShape) (b : rest.PackageShape) :
    (first.append rest).PackageShape := by
  induction first with
  | empty => exact b
  | basic _ _ ih | procedure _ _ ih => exact ⟨a.1, ih a.2⟩
  | conditional _ _ _ _ _ _ ih => exact ⟨a.1, a.2.1, a.2.2.1, ih a.2.2.2⟩
  | iteration _ _ _ _ _ _ ih => exact ⟨a.1, a.2.1, ih a.2.2⟩

/-- Splicing a statement in front of the application tail preserves source
order in both effect lists, including every alternative and loop body. -/
theorem Block.footprint_append (layout : FrameLayout) (prior : ExpressionFunctions.Prefix) (first rest : Block) :
    (first.append rest).footprint layout prior = (first.footprint layout prior).merge (rest.footprint layout prior) := by
  induction first with
  | empty => rfl
  | basic _ _ ih | procedure _ _ ih =>
    simp only [Block.append, Block.footprint, ih, EffectSummaries.merge_assoc]
  | conditional _ _ _ _ _ _ ih | iteration _ _ _ _ _ _ ih =>
    simp only [Block.append, Block.footprint, ih, EffectSummaries.merge_assoc]

theorem Block.captured_append {layout : FrameLayout} {prior : ExpressionFunctions.Prefix} {first rest : Block} {cells}
    (a : (first.footprint layout prior).CapturedIn cells) (b : (rest.footprint layout prior).CapturedIn cells) :
    ((first.append rest).footprint layout prior).CapturedIn cells := by
  rw [Block.footprint_append]
  intro cell member
  rcases (Effects.merge_captures _ _ _).mp member with firstReads | restReads
  · exact a cell firstReads
  · exact b cell restReads

end Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
