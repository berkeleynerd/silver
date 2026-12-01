module

public import Silver.ScalarControlScope

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
open Packages

theorem Block.LocalBinders.append {layout : FrameLayout} {first rest : Block}
    (head : first.LocalBinders layout) (tail : rest.LocalBinders layout) :
    (first.append rest).LocalBinders layout := by
  induction first with
  | empty => exact tail
  | basic _ _ ih | procedure _ _ ih => exact ih head
  | conditional _ _ _ _ _ _ ih => exact ⟨head.1, head.2.1, ih head.2.2⟩
  | iteration _ _ _ _ _ _ ih => exact ⟨head.1, head.2.1, ih head.2.2⟩

theorem Block.CallsMatch.append {env : Statements.Environment} {first rest : Block}
    (head : first.CallsMatch env) (tail : rest.CallsMatch env) :
    (first.append rest).CallsMatch env := by
  induction first with
  | empty => exact tail
  | basic _ _ ih => exact ih head
  | procedure _ _ ih => exact ⟨head.1, ih head.2⟩
  | conditional _ _ _ _ _ _ ih => exact ⟨head.1, head.2.1, ih head.2.2⟩
  | iteration _ _ _ _ _ _ ih => exact ⟨head.1, ih head.2⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
