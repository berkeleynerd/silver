module

public import Silver.ApplicationPackageSpecificationSeedSelection
public import Silver.ApplicationPackageInitializerInventory

@[expose] public section

namespace Silver.ApplicationPackageInitializers
open Compose Compose.Expressions Predicate Packages ApplicationPackageDeclarations ApplicationPackageObjectRows

/-- The Boolean load has the original static initializer's value under every
scalar-fitting and known-Boolean-fitting store. The reader library and source
checks are the actual original evaluator, including all its recursive calls. -/
theorem object_boolean_constant_seed {objects : ObjectLibraries}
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
        ScalarFunctions.Value.boolean (expression.evaluate values input inputValid integers flags) =
          (objectConstantSeed out).value) := by
  obtain ⟨expression, source, value⟩ := object_global_boolean_exact library checked text textValid frame framed info present kind
  refine ⟨expression, source, ?_⟩
  intro integers flags fitting known values input inputValid
  simpa only [objectConstantSeed, kind, ConstantSeed.value] using
    congrArg ScalarFunctions.Value.boolean (value integers flags fitting known values input inputValid)

end Silver.ApplicationPackageInitializers
