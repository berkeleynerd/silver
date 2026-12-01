module

public import Silver.ScalarCallStatementProgress
public import Silver.ScalarCallConditionalComposition

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
open Predicate Packages Statements Loops

/-- Branching changes neither the captured input nor the accumulated effect
prefix. The actually selected branch and its continuation preserve every
readonly scalar, including enclosing loop binders. -/
theorem Composition.progress {file ctx catalog static lengths before code after}
    (source : Composition file ctx catalog static lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog static lengths)
    {env : Statements.Environment} {layout : FrameLayout} {state result : Runtime}
    (unique : layout.Injective) (ran : code.run ctx env layout state = some result) :
    Progress ctx.analysis layout state result := by
  induction source generalizing state result with
  | empty => cases ran; exact Progress.refl _ _ _
  | basic head _ ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (head.progress readers unique first).trans (ih rest)
  | conditional guard incoming positive negative falseInput join tail ihYes ihNo ihTail =>
    obtain ⟨truth, _, selected⟩ := Option.bind_eq_some_iff.mp ran
    cases truth with
    | false =>
      obtain ⟨next, branch, rest⟩ := Option.bind_eq_some_iff.mp selected
      exact (ihNo branch).trans (ihTail rest)
    | true =>
      obtain ⟨next, branch, rest⟩ := Option.bind_eq_some_iff.mp selected
      exact (ihYes branch).trans (ihTail rest)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
