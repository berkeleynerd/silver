module

public import Silver.ScalarInitializerFlatDefaults
public import Silver.ScalarInitializerFlatSelection
public import Silver.ScalarInitializerStaticBoundCells

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open ArrayBindings.InitializerCells

set_option backward.dsimp.instances true

/-- An indexed component is nonstatic even if its captured interval happens to
be a singleton. A failed component is also rejected by a static-bound reader. -/
theorem index_observed_none
    (child : Frame → Source → Nat → Bool → ArrayReadMode → FullResult)
    (f : Frame) (text : Source) (p target : Nat) :
    StaticBounds.observed (indexAt child f text p target).toResult = none := by
  rw [indexAt, ArrayAtom.valueDenotation]
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- The default catalogue forbids user calls. Literal, scalar and attribute
arms therefore ignore the interval pool, while every component arm is
nonstatic. No relation between the two child readers or pools is required. -/
theorem default_atom_observed
    (userL userR : UserCall)
    (childL childR : Frame → Source → Nat → Bool → ArrayReadMode → FullResult)
    (names : Environment) (first after : Nat) (arrays : ArrayBindings.Table)
    (cellsL cellsR : Storage) (elaborating : Bool) (text : Source) (p : Nat)
    (mode : ArrayReadMode) :
    StaticBounds.observed
      (AtomSource.evaluate (AtomSource.modelCalls userL (indexAt childL))
        (defaultFrame names first after arrays cellsL elaborating) text p mode).toResult =
    StaticBounds.observed
      (AtomSource.evaluate (AtomSource.modelCalls userR (indexAt childR))
        (defaultFrame names first after arrays cellsR elaborating) text p mode).toResult := by
  rw [AtomSource.evaluate_selected, AtomSource.evaluate_selected]
  let left := defaultFrame names first after arrays cellsL elaborating
  let right := defaultFrame names first after arrays cellsR elaborating
  have same : AtomSource.selected left text p mode =
      AtomSource.selected right text p mode := rfl
  change StaticBounds.observed
      ((AtomSource.selected left text p mode).eval
        (AtomSource.modelCalls userL (indexAt childL)) left text p
        (AtomSource.physicalLocals left text p) mode
        (ScalarLiteral.read text (AtomSource.physicalLocals left text p).first)).toResult = _
  rw [same]
  cases chosen : AtomSource.selected right text p mode with
  | invalid => rfl
  | literal => rfl
  | scalar => rfl
  | «attribute» => rfl
  | array =>
    exact (index_observed_none childL _ _ _ _).trans
      (index_observed_none childR _ _ _ _).symm
  | call => exact False.elim ((AtomSource.selected_call chosen).2.1 rfl)


end Silver.ScalarExpression.Native.OutputReader.FlatReader
