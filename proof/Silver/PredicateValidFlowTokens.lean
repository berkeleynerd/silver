module

public import Silver.SourceTokenNormalization

@[expose] public section

namespace Silver.Predicate.SourceChecks.ValidFlowTokens

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete token sequence of the existing Valid_Flow source requirement. -/
def tokens : List String := ["facts", ".", "count", "=", "context", ".", "scalar_names", ".", "count", "and", "then", "(", "for", "all", "index", "in", "facts", ".", "values", "'", "range", "=>", "(", "if", "context", ".", "scalar_names", ".", "items", "(", "index", ")", ".", "mutable", "then", "not", "scalars", ".", "is_empty", "(", "facts", ".", "values", "(", "index", ")", ")", "and", "then", "included", "(", "facts", ".", "values", "(", "index", ")", ",", "context", ".", "scalar_names", ".", "items", "(", "index", ")", ".", "declared_bounds", ")", "elsif", "index", ">", "context", ".", "declaration_count", "then", "included", "(", "facts", ".", "values", "(", "index", ")", ",", "context", ".", "scalar_names", ".", "items", "(", "index", ")", ".", "bounds", ")", "elsif", "context", ".", "scalar_names", ".", "items", "(", "index", ")", ".", "bounds", ".", "lower", "<", "context", ".", "scalar_names", ".", "items", "(", "index", ")", ".", "bounds", ".", "upper", "then", "not", "scalars", ".", "is_empty", "(", "facts", ".", "values", "(", "index", ")", ")", "and", "then", "included", "(", "facts", ".", "values", "(", "index", ")", ",", "context", ".", "scalar_names", ".", "items", "(", "index", ")", ".", "bounds", ")", "else", "facts", ".", "values", "(", "index", ")", "=", "context", ".", "scalar_names", ".", "items", "(", "index", ")", ".", "bounds", ")", ")"]

/-- Normalize the complete literal independently of full-file source selection. -/
theorem normalized :
    Silver.SourceBridge.expectedTokens "Facts.Count = Context.Scalar_Names.Count and then (for all Index in Facts.Values'Range => (if Context.Scalar_Names.Items (Index).Mutable then not Scalars.Is_Empty (Facts.Values (Index)) and then Included (Facts.Values (Index), Context.Scalar_Names.Items (Index).Declared_Bounds) elsif Index > Context.Declaration_Count then Included (Facts.Values (Index), Context.Scalar_Names.Items (Index).Bounds) elsif Context.Scalar_Names.Items (Index).Bounds.Lower < Context.Scalar_Names.Items (Index).Bounds.Upper then not Scalars.Is_Empty (Facts.Values (Index)) and then Included (Facts.Values (Index), Context.Scalar_Names.Items (Index).Bounds) else Facts.Values (Index) = Context.Scalar_Names.Items (Index).Bounds))" = tokens := by
  unfold tokens
  normalize_expected_tokens <;> decide +kernel

end Silver.Predicate.SourceChecks.ValidFlowTokens
