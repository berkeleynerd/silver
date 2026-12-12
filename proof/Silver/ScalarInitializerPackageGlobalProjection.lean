module

public import Silver.ScalarInitializerPackageObjectNative

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose Predicate ApplicationPackageDeclarations

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem scalar_global (calls : Calls) (s : Frame) (nonlocal : s.localObject = false) :
    ((scalarStep calls s).map (finish calls)).getD {} =
      ⟨objectScalar calls.base s.text s.original s.first s.last s.constantEnd false s.result.object s.constraint,
        PackageBindings.emptyStateSet⟩ := by
  simp only [scalarStep, scalarValue, nonlocal, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.true_and, objectScalar, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  split <;> simp_all [finish, finishObject]
  split <;> rfl

private theorem boolean_global (calls : Calls) (s : Frame) (nonlocal : s.localObject = false)
    (empty : s.result.reads = PackageBindings.emptyStateSet) :
    ((booleanStep calls s).map (finish calls)).getD {} =
      ⟨objectBoolean calls.base s.text s.original s.first s.last s.constantEnd false s.result.object,
        PackageBindings.emptyStateSet⟩ := by
  simp only [booleanStep, booleanValue, booleanFields, nonlocal, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    objectBoolean, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  split
  · rfl
  · split <;> simp_all [finish, finishObject, objectBooleanFinish]
    split <;> rfl

private theorem values_global (calls : Calls) (s : Frame) (nonlocal : s.localObject = false)
    (empty : s.result.reads = PackageBindings.emptyStateSet) :
    (Tree.values .finished).eval calls s =
      ⟨if s.result.object.mark.kind = .integer then
          objectScalar calls.base s.text s.original s.first s.last s.constantEnd false s.result.object s.constraint
        else objectBoolean calls.base s.text s.original s.first s.last s.constantEnd false s.result.object,
        PackageBindings.emptyStateSet⟩ := by
  dsimp only [Tree.eval]
  split
  · exact scalar_global calls s nonlocal
  · exact boolean_global calls s nonlocal empty

/-- Both ordinary package objects and protected components use the nonlocal
typed suffix after their respective name checks select a live frame. -/
theorem typed_global (calls : Calls) (s : Frame) (nonlocal : s.localObject = false)
    (empty : s.result.reads = PackageBindings.emptyStateSet) (present : s.result.object.frame.position ≠ 0) :
    (Tree.typed (.values .finished)).eval calls s =
      ⟨objectTyped calls.base s.text s.original s.info s.first s.last s.colonEnd s.constantEnd false s.result.object,
        PackageBindings.emptyStateSet⟩ := by
  change ((typeStep calls s).map (fun q => (Tree.values .finished).eval calls q)).getD {} = _
  simp only [typeStep, objectTyped, objectInitialized, present, decide_false, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq]
  repeat' first
    | (solve | simp_all only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some,
        values_global, nonlocal, empty, ↓reduceIte])
    | split

/-- The actual nonlocal branch retains the old declaration value semantics
and returns an empty state-read mask. Local declarations use the separate
catalogue-aware branches and are absent from this specialization. -/
theorem global_projection (calls : Calls) (text : Source) (frame : ParserState)
    (info : PackageBindings.Metadata) (catalog : Visibility.Catalog) :
    run calls text frame info false catalog =
      ⟨objectStep calls.base text frame info false, PackageBindings.emptyStateSet⟩ := by
  change ((nameStep calls (initial calls text frame info false catalog)).map
    (fun q => (Tree.typed (.values .finished)).eval calls q)).getD {} = _
  simp only [initial, nameStep, objectStep, objectNameStep,
    Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  simp only [decide_eq_true_eq, Option.bind_eq_bind]
  by_cases present : frame.position = 0
  all_goals
    repeat' first
      | (solve | simp_all [typed_global, objectTyped])
      | split

end Silver.ScalarFunctions.Initializers.PackageObjectNative
