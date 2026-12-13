module

public import Silver.ScalarWorkerPackageGlobalScope
public import Silver.ProtectedComponentInitialValues
import Silver.BooleanBindingsNative
import Silver.ScalarExpressionNativeAlgebra
import Silver.ScalarInitializerPackageLocalDomains
import all Silver.ApplicationPackageRoutineClosedFrames
import all Silver.ApplicationPackageMainRuntimeInitialization

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageDeclarations
open ApplicationPackageNames ApplicationPackageFrames ApplicationPackageObjectRows
open ApplicationPackageFrameLayout ApplicationPackageRoutineClosedFrames
open ScalarFunctions.Initializers.PackageNoCalls

set_option backward.dsimp.instances true

variable {text : Source} {frame : ParserState} {info : Metadata} {name : NameSpan}

/-- Hiding a member or component removes rows from the actual initializer
tables and preserves the other fields used by the package value workers. -/
theorem hidden_scope (scope : GlobalScope text frame)
    (live : (hideOuter text frame info name).position ≠ 0) :
    GlobalScope text (hideOuter text frame info name) := by
  have rows := ApplicationPackageFrames.Native.hideOuter_rows live
  have kept := hideOuter_retains live
  exact ⟨⟨fun row member => scope.rows.scalar row (rows.1.subset member),
      fun flag member => scope.rows.boolean flag (rows.2.1.subset member),
      fun row member flag found => scope.rows.apart row (rows.1.subset member) flag (rows.2.1.subset found)⟩,
    kept.2.2.1.trans scope.strings, kept.2.1.trans scope.dynamic,
    (ScalarFunctions.Initializers.PackageObjectNative.hidden_arrays live).trans scope.arrays,
    hideOuter_elaborated live scope.elaborated⟩

private theorem hidden_apart (scope : GlobalScope text frame)
    (live : (hideOuter text frame info name).position ≠ 0) :
    (∀ row ∈ (hideOuter text frame info name).scalarNames,
      Named.equalName text row.first row.after name.first name.after = false) ∧
    (∀ flag ∈ (hideOuter text frame info name).booleanNames,
      Named.equalName text flag.first flag.after name.first name.after = false) := by
  have rows := (hidden_scope scope live).rows
  constructor
  · intro row member
    have miss := hideOuter_scalar_unselected live row member
    apply equalName_false_symm
    simpa only [scalarMatches, (rows.scalar row member).1, decide_true, Bool.true_and] using miss
  · intro flag member
    have bare := (rows.boolean flag member).1
    rw [(hideOuter_initial_tables live).2] at member
    apply equalName_false_symm
    simpa only [booleanMatches, bare, decide_true, Bool.true_and, Bool.not_eq_true']
      using (List.mem_filter.mp member).2

/-- Before the new row is installed, neither lookup can resolve the defining
name. This applies even when the declaration shadows a package constant. -/
theorem hidden_misses (scope : GlobalScope text frame)
    (live : (hideOuter text frame info name).position ≠ 0) :
    let h := hideOuter text frame info name
    ScalarExpression.lookup text h.scalarNames name.first name.after = 0 ∧
      BooleanBindings.lookup text h.booleanNames name.first name.after = 0 := by
  let h := hideOuter text frame info name
  have apart := hidden_apart scope live
  constructor
  · apply Classical.byContradiction
    intro hit
    have member := ScalarExpression.Native.binding_mem (Nat.pos_of_ne_zero hit)
      (ScalarExpression.lookup_bound text h.scalarNames name.first name.after)
    have spelled := scalarLookupFrom_spelling (text := text) (names := h.scalarNames)
      (first := name.first) (after := name.after) (count := h.scalarNames.length) rfl hit
    exact Bool.eq_false_iff.mp (apart.1 _ member) spelled
  · apply Classical.byContradiction
    intro hit
    have member := BooleanBindings.Native.binding_mem (Nat.pos_of_ne_zero hit)
      (BooleanBindings.lookup_bound text h.booleanNames name.first name.after)
    have spelled := booleanLookupFrom_spelling (text := text) (names := h.booleanNames)
      (first := name.first) (after := name.after) (count := h.booleanNames.length) rfl hit
    exact Bool.eq_false_iff.mp (apart.2 _ member) spelled

private theorem component_names {out : ObjectResult} (scope : GlobalScope text frame)
    (live : (hideOuter text frame info name).position ≠ 0)
    (storage : Appended (hideOuter text frame info name) name out) :
    GlobalNames text out.frame.scalarNames out.frame.booleanNames := by
  have allowed : Named.forbiddenName text name.first name.after = false := by
    apply Bool.eq_false_iff.mpr
    intro forbidden
    apply live
    simp only [hideOuter, forbidden, Bool.true_or, ite_true, invalidState]
  have prior := (hidden_scope scope live).rows
  have apart := hidden_apart scope live
  cases kind : out.mark.kind with
  | integer =>
    obtain ⟨_, installed, kept⟩ := storage.integerStorage kind
    rw [installed, kept]
    refine ⟨?_, prior.boolean, ?_⟩
    · intro row member
      rcases List.mem_append.mp member with old | added
      · exact prior.scalar row old
      · cases List.mem_singleton.mp added
        exact ⟨rfl, allowed⟩
    · intro row member flag found
      rcases List.mem_append.mp member with old | added
      · exact prior.apart row old flag found
      · cases List.mem_singleton.mp added
        exact equalName_false_symm (apart.2 flag found)
  | boolean =>
    obtain ⟨_, installed, kept⟩ := storage.booleanStorage kind
    rw [installed, kept]
    refine ⟨prior.scalar, ?_, ?_⟩
    · intro flag member
      rcases List.mem_append.mp member with old | added
      · exact prior.boolean flag old
      · cases List.mem_singleton.mp added
        exact ⟨rfl, allowed⟩
    · intro row found flag member
      rcases List.mem_append.mp member with old | added
      · exact prior.apart row found flag old
      · cases List.mem_singleton.mp added
        exact apart.1 row found

private theorem component_fields {reader : BooleanElaboration.Native.Reader}
    (valid : ValidText text) (base : ReaderFrame text (componentBase text frame info))
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    let following := (readComponent reader text frame info).frame
    ReaderFrame text following ∧ Retains (componentBase text frame info) following ∧
      following.arrayNames = (componentBase text frame info).arrayNames := by
  dsimp only [readComponent] at present ⊢
  split at present
  · exact (present rfl).elim
  · rename_i accepted
    rw [ite_eq_right accepted]
    have named : PackageBindings.validName (metadataText text)
        ⟨skipAt text frame.position, nameAfter text (skipAt text frame.position)⟩ = true := by
      apply Bool.of_not_eq_false
      intro failed
      apply accepted
      simp only [modelObjectCalls, failed, Bool.not_false, Bool.true_or]
    have span := (ApplicationPackageNames.Native.validName_domain named).2
    have colon := fixedAfter_result_bound text (nameAfter text (skipAt text frame.position)) ":" false (by decide)
    have constant := fixedAfter_result_bound text
      (tokenAfter text (nameAfter text (skipAt text frame.position)) (.symbol ":")) "constant" true (by decide)
    exact ⟨objectTyped_reader_frame reader valid frame info _ _ _ _ false _ (fun _ => base)
        span colon constant present,
      (ApplicationPackageRoutineClosedFrames.typed_retains present).2,
      (ApplicationPackageMain.RuntimeArraySeed.typed_retains present).2⟩

/-- One successful component supplies the complete scope for the next
iteration, independently of capacity checks on the metadata table. -/
theorem component_scope {reader : BooleanElaboration.Native.Reader}
    (valid : ValidText text) (framed : ReaderFrame text frame) (scope : GlobalScope text frame)
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    ReaderFrame text (readComponent reader text frame info).frame ∧
      GlobalScope text (readComponent reader text frame info).frame := by
  have live : (hideOuter text frame info (objectName text frame)).position ≠ 0 :=
    readComponent_base_live present
  have hidden := hidden_scope scope live
  have stored := readComponent_storage present
  have initialized := readComponent_initialization reader text frame framed info present
  obtain ⟨nextFrame, kept, arrays⟩ := component_fields valid initialized.base present
  exact ⟨nextFrame, component_names scope live stored,
    kept.2.2.1.trans hidden.strings, kept.2.1.trans hidden.dynamic, arrays.trans hidden.arrays,
    appended_elaborated stored hidden.elaborated initialized.singleton⟩

end Silver.Packages.ProtectedObjects.Specification
