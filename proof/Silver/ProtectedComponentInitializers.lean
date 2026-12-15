module

public import Silver.ProtectedComponentTypes

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageNames
open ApplicationPackageObjectRows ApplicationPackageInitializers

set_option backward.dsimp.instances true

/-- The entry scope used by a protected private cell's original initializer. -/
def componentBase (text : Source) (frame : ParserState) (info : Metadata) : ParserState :=
  ApplicationPackageFrames.hideOuter text frame info (objectName text frame)

/-- These witnesses retain the actual call, its entry scope and computed static
value. The declaration's final frame is never substituted for that scope. -/
structure ComponentInitialization (reader : BooleanElaboration.Native.Reader) (text : Source)
    (frame : ParserState) (info : Metadata) (object : ObjectResult) : Prop where
  read : readComponent reader text frame info = object
  name : object.name = objectName text frame
  base : ReaderFrame text (componentBase text frame info)
  calls : ValueCalls text (componentBase text frame info)
    (objectName text frame).first (objectName text frame).after object
  singleton : object.initialBounds.lower = object.initialBounds.upper
  boolean : object.mark.kind = .boolean →
    reader text (componentBase text frame info) object.initFirst = ⟨object.initAfter,object.booleanValue⟩

/-- An accepted protected cell carries the same static scalar/Boolean value
proof interfaces as an ordinary object, using its actual Hide_Outer entry. -/
theorem readComponent_initialization (reader : BooleanElaboration.Native.Reader) (text : Source)
    (frame : ParserState) (framed : ReaderFrame text frame) (info : Metadata)
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    ComponentInitialization reader text frame info (readComponent reader text frame info) := by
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
    have live : base.position ≠ 0 := by
      intro zero
      apply present
      dsimp only [objectTyped]
      rw [ite_eq_left (by simpa only [decide_eq_true_eq] using zero)]
      rfl
    have baseFrame : ReaderFrame text base := framed.hide_outer info name live
    have hidden : seed.frame.position ≠ 0 → ReaderFrame text seed.frame := fun _ => baseFrame
    have colonBound : ValidCursor text colon := fixedAfter_result_bound text _ ":" false (by decide)
    have constantBound : ValidCursor text constant := fixedAfter_result_bound text _ "constant" true (by decide)
    rw [same]
    exact ⟨same,
      (objectTyped_rows reader text frame info name.first name.after colon constant false seed rfl present).nameEq,
      baseFrame,
      objectTyped_value_calls reader text frame info name.first name.after colon constant false seed
        hidden colonBound constantBound present,
      objectTyped_global_singleton reader text frame info name.first name.after colon constant seed present,
      objectTyped_global_boolean_call reader text frame info name.first name.after colon constant seed present⟩

end Silver.Packages.ProtectedObjects.Specification
