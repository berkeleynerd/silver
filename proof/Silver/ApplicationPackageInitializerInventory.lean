module

public import Silver.ApplicationPackageObjectInventories
public import Silver.ApplicationStaticBooleanReaderImports

@[expose] public section

namespace Silver.ApplicationPackageInitializers
open Compose Compose.Expressions Predicate ApplicationPackageDeclarations
open ApplicationPackageObjectRows ApplicationPackageNames

set_option backward.dsimp.instances true

/-- The immutable Boolean seed is the value of an expression reconstructed
from the original static-reader bodies and imports. The conclusion ranges over
every scalar-fitting and known-Boolean-fitting elaboration store. -/
theorem object_global_boolean_exact {objects : ObjectLibraries}
    (library : BooleanElaboration.Native.SourceImports.Library objects)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    (text : Source) (textValid : ValidText text) (frame : ParserState)
    (framed : ReaderFrame text frame) (info : PackageBindings.Metadata)
    (present : (objectStep (modelObjectCalls library.condition) text frame info false).frame.position ≠ 0)
    (kind : (objectStep (modelObjectCalls library.condition) text frame info false).mark.kind = .boolean) :
    let out := objectStep (modelObjectCalls library.condition) text frame info false
    let base := initializerBase text frame info (objectName text frame) false
    ∃ expression,
      BooleanElaboration.Native.ExpressionAt text base .condition out.initFirst expression out.initAfter ∧
      (∀ integers flags, Integer.Fits (ScalarExpression.ranges base.scalarNames) integers →
        BooleanBindings.KnownFits base.booleanNames flags → ∀ values input inputValid,
        expression.evaluate values input inputValid integers flags = out.booleanValue) := by
  let out := objectStep (modelObjectCalls library.condition) text frame info false
  let base := initializerBase text frame info (objectName text frame) false
  have original : library.condition text base out.initFirst = ⟨out.initAfter, out.booleanValue⟩ :=
    object_global_boolean_call library.condition text frame info present kind
  have calls := object_value_calls library.condition text frame framed info false present
  have baseFrame := object_initializer_frame library.condition text frame framed info false present
  have succeeded : (library.condition text base out.initFirst).after ≠ 0 := by
    rw [original]
    exact (calls.boolean kind).2
  have domain : BooleanElaboration.Native.SourceChecks.Domain text base out.initFirst :=
    ⟨textValid, baseFrame.typed, baseFrame.valid, calls.cursor⟩
  obtain ⟨expression, reading, evaluation⟩ := library.condition_source checked text base out.initFirst domain succeeded
  rw [original] at reading evaluation
  refine ⟨expression, reading, ?_⟩
  intro integers flags scalarFits booleanFits values input inputValid
  exact BooleanElaboration.evaluate_sound scalarFits booleanFits values input inputValid expression out.booleanValue evaluation

end Silver.ApplicationPackageInitializers
