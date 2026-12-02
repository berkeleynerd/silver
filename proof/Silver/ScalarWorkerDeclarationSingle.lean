module

public import Silver.ScalarWorkerDeclarationReaders
public import Silver.ScalarInitializerSingleRoute

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ConditionNative.Reached ApplicationPackageDeclarations

attribute [local irreducible] WorkerScanner.readDeclarations MainPhysical.readDeclarations fromHeader
  closedBody argumentAt singleHeader Single.chosenScan

/-- Both single-file forms call Read_Declarations on their positive chosen
header. The result comparison also covers a subsequent failed declaration. -/
theorem single_read (lib : PhysicalLibrary) {text : Source} (legal : Expressions.ValidText text)
    (form : Predicate.Form) (present : (Single.chosenScan text form).state.position ≠ 0) :
    (WorkerScanner.readDeclarations lib.toPhysicalWorkers (closedBody lib.toPhysicalWorkers) (.single text)
      ⟨(Single.chosenScan text form).state, emptyFacts.cells⟩ form.hasArguments {}).control =
        (singleDeclarations text form).control := by
  let position := singleHeader text form.hasArguments
  let s := singleStart position 1
  have chosen : (if form.hasArguments then argumentAt text s.parser else s.parser).position ≠ 0 :=
    Single.chosenState text form ▸ present
  have positive : position ≠ 0 := headerPositive (text := text) (s := s.parser) (arguments := form.hasArguments) chosen
  have typed : ({} : PackageBindings.Metadata).Typed := by
    simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  have writes : CompletedFunctionWrites {} := by
    intro i pos bound
    exact False.elim ((Nat.not_le_of_gt pos) bound)
  have schema : Packages.StateSchema.Valid [] := ⟨List.Pairwise.nil, fun _ empty => by cases empty⟩
  have workers := originalReaders lib (file := .single text) (info := {}) True.intro legal (Nat.zero_le _) typed writes
  have all := afterHeader (lib := lib) (body := closedBody lib.toPhysicalWorkers) (file := .single text)
    (s := s) (info := {}) (stores := freshStores emptyFrame) True.intro legal schema workers form.hasArguments
    (singleMainStoredPrefix text position 1 [] .empty {}) (ExpressionFunctions.Prefix.empty_valid []) ScalarProcedures.Environment.empty_valid
    (fun _ => singleFrame positive (singleHeader_bound text form.hasArguments)) (fun _ => emptyFacts_fits _)
    (fun _ _ _ => (by decide : (Integer.Interval.singleton 0).Bounded)) chosen
  refine Eq.trans ?_ (Single.chosenDeclarations text form present)
  unfold Single.declared
  rw [Single.chosenState]
  exact congrArg (fun result : State => result.control) all

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
