module

public import Silver.ScalarExpressionImportMeaning
public import Silver.ScalarExpressionSourceChecks
public import Silver.ArrayBindingsSourceBridge

@[expose] public section

/-! Actual-source scalar-expression correspondence. The interpreted bodies
leave every call arbitrary; imported helper meanings and exact native
refinements identify the implementation by well-founded uniqueness. -/
namespace Silver.ScalarExpression.SourceBridge

theorem interpreted_array_helpers (calls : Native.Calls) (source : InterpretedSource calls) :
    ArrayBindings.SourceBridge.InterpretedSource calls.arrays :=
  ⟨source.primitives.arrayPrimitives, source.primitives.arrayEquations⟩

theorem actual_source_correspondence : SourceChecks.CheckedSource ∧
    ∀ calls, InterpretedSource calls → ∀ text, Native.ValidText text → ∀ position names maskFirst maskAfter allowSign,
      position ≤ text.length + 1 → ValidEnvironment text names → ValidMask text maskFirst maskAfter →
      calls.readExpression text position names maskFirst maskAfter allowSign =
        read text position names maskFirst maskAfter allowSign :=
  ⟨SourceChecks.checked_source, interpreted_readExpression⟩

theorem actual_table_source_correspondence : SourceChecks.CheckedSource ∧
    ArrayBindings.SourceChecks.CheckedSource ∧
    ∀ calls, InterpretedSource calls → ∀ text, Native.ValidText text →
      ∀ position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads,
      position ≤ text.length + 1 → ValidEnvironment text names → ValidMask text maskFirst maskAfter →
      ArrayBindings.ValidTable text arrays → ArrayBindings.ValidInitials initials →
      calls.readExpression text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =
        ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads :=
  ⟨SourceChecks.checked_source, ArrayBindings.SourceChecks.checked_source, interpreted_readExpression_table⟩

theorem actual_attribute_source_correspondence : SourceChecks.CheckedSource ∧
    ArrayBindings.SourceChecks.CheckedSource ∧
    ∀ calls, InterpretedSource calls → ∀ text, Native.ValidText text →
      ∀ position names arrays maskFirst maskAfter rangeQuery,
      position ≤ text.length + 1 → ValidEnvironment text names → ValidMask text maskFirst maskAfter →
      ArrayBindings.ValidTable text arrays →
      calls.readArrayAttribute text position names arrays maskFirst maskAfter rangeQuery =
        ArrayAttributes.read text position names arrays maskFirst maskAfter rangeQuery :=
  ⟨SourceChecks.checked_source, ArrayBindings.SourceChecks.checked_source, interpreted_arrayAttribute⟩

end Silver.ScalarExpression.SourceBridge
