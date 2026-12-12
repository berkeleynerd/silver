module

public import Silver.ProtectedSpecificationSeeds
public import Silver.ProtectedPackageInitializers

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations
open ApplicationPackageNames ApplicationPackageInitializers ApplicationPackageObjectRows
open ApplicationPackageExportRows

private theorem routine_tables {calls : SpecificationCalls} {text : Source} {before after : SpecificationState}
    (step : specificationRoutine calls text before = .next after) :
    after.exports.scalarNames = before.exports.scalarNames ∧
      after.exports.booleanNames = before.exports.booleanNames := by
  dsimp only [specificationRoutine] at step
  split at step
  · cases step
  · obtain ⟨same, _⟩ := continue_specification_next step
    rw [same]
    exact ⟨rfl, rfl⟩

/-- Once a protected declaration has completed, the actual package loop can
only continue through a routine signature. It cannot add a later public value. -/
theorem package_owned_routine {reader text before after}
    (owned : before.info.protectedObject ≠ {})
    (step : packageStep reader text before = .next after) :
    specificationRoutine (modelSpecificationCalls reader) text before = .next after := by
  dsimp only [packageStep] at step
  split at step
  · cases step
  · rename_i notEnd
    split at step
    · simp only [protectedItem, CellHistory.declaration_rejects_owned reader text before.exports before.info owned] at step
      cases step
    · split at step
      · cases step
      · rename_i admitted
        have callable : tokenAfter text before.exports.position (.word "function") ≠ 0 ∨
            tokenAfter text before.exports.position (.word "procedure") ≠ 0 := by
          by_cases function : tokenAfter text before.exports.position (.word "function") = 0
          · exact Or.inr (fun procedure => admitted ⟨owned, function, procedure⟩)
          · exact Or.inl function
        change (if tokenAfter text before.exports.position (.word "end") ≠ 0 then _ else
          if tokenAfter text before.exports.position (.word "function") ≠ 0 ∨
            tokenAfter text before.exports.position (.word "procedure") ≠ 0 then _ else _) = _ at step
        rwa [ite_eq_right notEnd, ite_eq_left callable] at step

theorem package_owned_tables {reader text before after}
    (owned : before.info.protectedObject ≠ {})
    (step : packageStep reader text before = .next after) :
    after.exports.scalarNames = before.exports.scalarNames ∧
      after.exports.booleanNames = before.exports.booleanNames :=
  routine_tables (package_owned_routine owned step)

private theorem finish_tables {calls : SpecificationCalls} {text : Source} {state : SpecificationState}
    (accepted : (finishSpecification calls text state).exports.position ≠ 0) :
    (finishSpecification calls text state).exports.scalarNames = state.exports.scalarNames ∧
      (finishSpecification calls text state).exports.booleanNames = state.exports.booleanNames := by
  dsimp only [finishSpecification] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i checked
    rw [ite_eq_right checked]
    exact ⟨rfl, rfl⟩

theorem packageLoop_owned_tables (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) (owned : state.info.protectedObject ≠ {})
    (accepted : (packageLoop reader text state).exports.position ≠ 0) :
    (packageLoop reader text state).exports.scalarNames = state.exports.scalarNames ∧
      (packageLoop reader text state).exports.booleanNames = state.exports.booleanNames := by
  cases step : packageStep reader text state with
  | returned result =>
    have stopped : packageLoop reader text state = result := by rw [packageLoop, step]
    rw [stopped] at accepted
    have rejected := CellHistory.step_rejected reader text state
    rw [step] at rejected
    exact False.elim (accepted rejected)
  | ready last =>
    have same := package_ready_same step
    cases same
    have stopped : packageLoop reader text state =
        finishSpecification (modelSpecificationCalls reader) text state := by rw [packageLoop, step]
    rw [stopped] at accepted ⊢
    exact finish_tables accepted
  | next following =>
    have continued : packageLoop reader text state = packageLoop reader text following := by
      rw [packageLoop, step]
    rw [continued] at accepted ⊢
    have fields := CellHistory.owned_step reader text state owned
    rw [step] at fields
    have owner : following.info.protectedObject = state.info.protectedObject := congrArg CellHistory.Fields.owner fields
    have nextOwned : following.info.protectedObject ≠ {} := fun empty => owned (owner.symm.trans empty)
    have rest := packageLoop_owned_tables reader text following nextOwned accepted
    have current := package_owned_tables owned step
    exact ⟨rest.1.trans current.1, rest.2.trans current.2⟩
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) ‹_›
  omega

theorem PackagePrefix.evaluation {reader text before after} (path : PackagePrefix reader text before after) :
    packageLoop reader text before = packageLoop reader text after := by
  induction path with
  | here => rfl
  | next step _ tail => rw [packageLoop, step]; exact tail

/-- Source order reaches each prefix through the original dispatches. The
constant range map is carried only to derive order and is never postulated as
a semantic package-entry certificate. -/
theorem PackagePrefix.seeded_order {reader text before after}
    (path : PackagePrefix reader text before after) (valid : ValidText text)
    (typed : SpecificationMetadataTypes.StateTyped text before)
    (ordered : FrameOrder before.exports) {ranges : SharedRanges}
    (initial : ConstantRangeRows ranges before.exports.scalarNames) :
    FrameOrder after.exports ∧ ∃ final, ConstantRangeRows final after.exports.scalarNames := by
  induction path generalizing ranges with
  | here => exact ⟨ordered, ranges, initial⟩
  | @next state following last step _ tail =>
    have followingTyped := PackageTypes.step reader valid state typed
    rw [step] at followingTyped
    by_cases selected : packageWord text state.exports.position "protected" ≠ 0
    · obtain ⟨_, integers, booleans⟩ := package_protected_exports selected step
      exact tail followingTyped (reframe ordered integers booleans (Nat.le_of_lt (package_step_progress step).1))
        (by rwa [integers])
    · have absent : packageWord text state.exports.position "protected" = 0 := by omega
      obtain ⟨inventory, source, _⟩ := specification_next_inventory reader valid typed.2 (package_ordinary_next absent step)
      obtain ⟨followingOrder, _, followingRows⟩ := SpecificationSyntax.seed_rows source ordered initial
      exact tail followingTyped followingOrder followingRows

/-- The package's returned public scalar/Boolean bindings are exactly those
present before its protected declaration. Their source order is derived at
that original declaration cursor, before any private component is read. -/
theorem PackageHistory.public_prefix {reader text info result}
    (history : PackageHistory reader text info result)
    (source : ExportSource reader text info result)
    (witness : PrivatePrefix reader text history.entry result)
    (valid : ValidText text) (typed : info.Typed) (accepted : result.exports.position ≠ 0) :
    FrameOrder witness.before.exports ∧
      result.exports.scalarNames = witness.before.exports.scalarNames ∧
      result.exports.booleanNames = witness.before.exports.booleanNames := by
  have firstSame : source.first = history.entry :=
    SpecificationStart.loop.inj (source.entered.symm.trans history.entered)
  have initialOrder : FrameOrder history.entry.exports := firstSame ▸ source.first_order
  have initialTyped : SpecificationMetadataTypes.StateTyped text history.entry :=
    firstSame ▸ source.first_typed valid typed
  have empty : history.entry.exports.scalarNames = [] := firstSame ▸ source.first_empty.1
  have initialRows : ConstantRangeRows ⟨Integer.emptyRanges, Integer.emptyRanges⟩ history.entry.exports.scalarNames := by
    simp only [empty, ConstantRangeRows, List.not_mem_nil, false_implies, implies_true]
  have atDeclaration := (witness.path.seeded_order valid initialTyped initialOrder initialRows).1
  have reached : packageLoop reader text witness.before = result := witness.path.evaluation.symm.trans history.evaluated
  have continued : packageLoop reader text witness.after = result := by
    rw [packageLoop, witness.continued] at reached
    exact reached
  obtain ⟨_, _, afterInfo⟩ := CellHistory.protected_next witness.selected witness.continued
  have declarationOwner := ((read_post reader text witness.before.exports witness.before.info).2.2 witness.accepted).2.2.2.1
  have owner : witness.after.info.protectedObject ≠ {} := by rwa [afterInfo]
  have afterAccepted : (packageLoop reader text witness.after).exports.position ≠ 0 := by rwa [continued]
  have rest := packageLoop_owned_tables reader text witness.after owner afterAccepted
  rw [continued] at rest
  have current := package_protected_exports witness.selected witness.continued
  exact ⟨atDeclaration, rest.1.trans current.2.1, rest.2.trans current.2.2⟩

end Silver.Packages.ProtectedObjects.Specification
