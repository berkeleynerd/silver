module

public import Silver.ProtectedComponentInitializers
public import Silver.ProtectedSpecificationTypes
public import Silver.ProtectedSpecificationHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageNames
open ApplicationPackageObjectRows ApplicationPackageInitializers

set_option backward.dsimp.instances true

/-- The exact type/constraint suffix runs in the component's Hide_Outer frame. -/
theorem readComponent_header (reader : BooleanElaboration.Native.Reader) (text : Source)
    (frame : ParserState) (framed : ReaderFrame text frame) (info : Metadata)
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    let name := objectName text frame
    let colon := tokenAfter text name.after (.symbol ":")
    let constant := tokenAfter text colon (.word "constant")
    HeaderCalls reader text (componentBase text frame info) info colon constant
      (readComponent reader text frame info) := by
  have initialized := readComponent_initialization reader text frame framed info present
  dsimp only [readComponent] at present
  split at present
  · exact (present rfl).elim
  · rename_i accepted
    let name := objectName text frame
    let base := componentBase text frame info
    let colon := tokenAfter text name.after (.symbol ":")
    let constant := tokenAfter text colon (.word "constant")
    let seed : ObjectResult := {invalidObject with name, frame := base}
    change (objectTyped (modelObjectCalls reader) text frame info name.first name.after colon constant false seed).frame.position ≠ 0 at present
    have same : readComponent reader text frame info =
        objectTyped (modelObjectCalls reader) text frame info name.first name.after colon constant false seed :=
      ite_eq_right accepted
    dsimp only
    rw [same]
    exact objectTyped_header_calls reader text frame info name.first name.after colon constant false seed
      (fun _ => initialized.base)
      (fixedAfter_result_bound text _ ":" false (by decide))
      (fixedAfter_result_bound text _ "constant" true (by decide)) present

/-- Original range and RHS syntax in the actual hidden entry scope. -/
def ComponentSyntaxAt (text : Source) (frame : ParserState) (info : Metadata)
    (out : ObjectResult) (syntaxTree : ObjectSyntax) : Prop :=
  let name := objectName text frame
  let base := componentBase text frame info
  let mark := packageTypeAt text base info (objectTypePosition text frame)
  (if mark.kind = .integer then
      RangeSyntaxAt text base.scalarNames mark.after mark.bounds
        (objectRange text frame base info) syntaxTree.ranges
    else syntaxTree.ranges = []) ∧ syntaxTree.value.SourceAt text base name.first name.after out

def componentObligations (text : Source) (frame : ParserState) (info : Metadata)
    (out : ObjectResult) (syntaxTree : ObjectSyntax) : List Predicate.Obligation :=
  let name := objectName text frame
  let base := componentBase text frame info
  (rangeObligations base.scalarNames syntaxTree.ranges).map .scalar ++
    syntaxTree.value.obligations base name.first name.after out

/-- Complete range/RHS obligations, including target containment, come from the
accepted component reader. The type header is retained separately and exactly. -/
theorem readComponent_inventory (reader : BooleanElaboration.Native.Reader) (text : Source)
    (textValid : ValidText text) (frame : ParserState) (framed : ReaderFrame text frame)
    (info : Metadata) (present : (readComponent reader text frame info).frame.position ≠ 0) :
    ∃ syntaxTree : ObjectSyntax,
      ComponentSyntaxAt text frame info (readComponent reader text frame info) syntaxTree ∧
      Predicate.discharged
        (componentObligations text frame info (readComponent reader text frame info) syntaxTree) = true := by
  let name := objectName text frame
  let base := componentBase text frame info
  let mark := packageTypeAt text base info (objectTypePosition text frame)
  have initialized := readComponent_initialization reader text frame framed info present
  obtain ⟨value, valueSource, valueChecks⟩ := initialized.calls.syntax textValid initialized.base
  have header := readComponent_header reader text frame framed info present
  change ValidCursor text (objectTypePosition text frame) ∧ mark.after ≠ 0 ∧ ValidCursor text mark.after ∧
    (objectRange text frame base info).after ≠ 0 ∧ _ at header
  by_cases integer : mark.kind = .integer
  · have selected : objectRange text frame base info =
        scalarConstraintAt text mark.after base.scalarNames mark.bounds := by
      change (if mark.kind = .integer then _ else _) = _
      rw [ite_eq_left integer]
    have rangeRead : ScalarConstraintAt (arrays := {}) text base.scalarNames mark.after mark.bounds
        (objectRange text frame base info) := by
      have live : (scalarConstraintAt text mark.after base.scalarNames mark.bounds).after ≠ 0 := by
        simpa only [selected] using header.2.2.2.1
      rw [selected]
      exact scalarConstraintAt_sound text mark.after base.scalarNames header.2.2.1 live
    obtain ⟨expressions, rangeSource, rangeChecks⟩ := constraint_inventory rangeRead
    refine ⟨⟨expressions, value⟩, ?_, ?_⟩
    · change (if mark.kind = .integer then _ else _) ∧ _
      rw [ite_eq_left integer]
      exact ⟨rangeSource, valueSource⟩
    · exact (Predicate.discharged_append _ _).trans
        (by rw [Predicate.scalar_discharged, rangeChecks, valueChecks]; rfl)
  · refine ⟨⟨[], value⟩, ?_, ?_⟩
    · change (if mark.kind = .integer then _ else _) ∧ _
      rw [ite_eq_right integer]
      exact ⟨rfl, valueSource⟩
    · exact valueChecks

/-- A consumed component row retains the original scope, type call, complete
range/RHS syntax, and every automatically discharged obligation. -/
structure ComponentInitializerRow (reader : BooleanElaboration.Native.Reader) (text : Source) where
  before : State
  syntaxTree : ObjectSyntax
  initialized : ComponentInitialization reader text before.inner before.info
    (readComponent reader text before.inner before.info)
  header : HeaderCalls reader text (componentBase text before.inner before.info) before.info
    (tokenAfter text (objectName text before.inner).after (.symbol ":"))
    (tokenAfter text (tokenAfter text (objectName text before.inner).after (.symbol ":")) (.word "constant"))
    (readComponent reader text before.inner before.info)
  source : ComponentSyntaxAt text before.inner before.info
    (readComponent reader text before.inner before.info) syntaxTree
  checked : Predicate.discharged
    (componentObligations text before.inner before.info
      (readComponent reader text before.inner before.info) syntaxTree) = true

def ComponentInitializerRow.object {reader text} (row : ComponentInitializerRow reader text) : ObjectResult :=
  readComponent reader text row.before.inner row.before.info

def ComponentInitializerRow.obligations {reader text} (row : ComponentInitializerRow reader text) :
    List Predicate.Obligation :=
  componentObligations text row.before.inner row.before.info row.object row.syntaxTree

/-- The inventory follows the actual component loop, rather than an unrelated
list of checked declarations. -/
inductive ComponentInitializerInventory (reader : BooleanElaboration.Native.Reader) (text : Source) :
    State → List (ComponentInitializerRow reader text) → SpecificationResult → Prop
  | finished {state result}
      (step : componentStep (modelReaders reader) text state = .finished result) :
      ComponentInitializerInventory reader text state [] result
  | next {row following rows result}
      (step : componentStep (modelReaders reader) text row.before = .next following)
      (rest : ComponentInitializerInventory reader text following rows result) :
      ComponentInitializerInventory reader text row.before (row :: rows) result

theorem ComponentReads.initializer_inventory {reader text state objects result}
    (trace : ComponentReads reader text state objects result) (valid : ValidText text)
    (typed : Types.StateTyped text state) (accepted : result.exports.position ≠ 0) :
    ∃ rows, ComponentInitializerInventory reader text state rows result ∧
      rows.map ComponentInitializerRow.object = objects := by
  induction trace with
  | rejected => exact (accepted rfl).elim
  | finished step => exact ⟨[], .finished step, rfl⟩
  | @next state following objects result step rest ih =>
    have nextTyped := Types.component_typed reader valid state typed
    rw [step] at nextTyped
    obtain ⟨_, _, progress, inner, _, _, _⟩ := accepted_component step
    rw [inner] at progress
    have present : (readComponent reader text state.inner state.info).frame.position ≠ 0 := by
      change state.inner.position < (readComponent reader text state.inner state.info).frame.position at progress
      omega
    obtain ⟨syntaxTree, source, checked⟩ :=
      readComponent_inventory reader text valid state.inner typed.inner state.info present
    let row : ComponentInitializerRow reader text := ⟨state, syntaxTree,
      readComponent_initialization reader text state.inner typed.inner state.info present,
      readComponent_header reader text state.inner typed.inner state.info present, source, checked⟩
    obtain ⟨rows, inventory, ordered⟩ := ih nextTyped accepted
    exact ⟨row :: rows, .next (row := row) step inventory, congrArg (List.cons row.object) ordered⟩

theorem ComponentInitializerInventory.discharged {reader text state rows result}
    (inventory : ComponentInitializerInventory reader text state rows result) :
    Predicate.discharged (rows.flatMap ComponentInitializerRow.obligations) = true := by
  induction inventory with
  | finished => rfl
  | @next row _ _ _ _ _ ih =>
    have checked : Predicate.discharged row.obligations = true := row.checked
    simp only [List.flatMap_cons, Predicate.discharged_append, checked, ih, Bool.and_self]

end Silver.Packages.ProtectedObjects.Specification
