module

public import Silver.ScalarInitializerArrayValueContracts
public import Silver.ScalarInitializerArraySourceLexing
meta import Silver.CertificateWitness

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Initializers.NativeArrayModels.SourceNormalization
open SourceBridge

/-! Keep dynamic string evaluation separate from its checked lexical image.
The generic renderer bridge covers every kind and name, before specialization. -/

private def runtimePostText (k : Kind) (name : String) : String :=
  let r := name ++ "'Result"
  (
    "Valid_State (Text, " ++ r ++ ") and then (if " ++ r ++ ".Position /= 0 then " ++ r ++ ".Position >= Position" ++
    " and then " ++ r ++ " = (Result_State with delta Position => " ++ r ++ ".Position, Direct_Callees => " ++ r ++ ".Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, " ++ r ++ ".Direct_Uses (Names.Validity_Call)), Array_Names =>" ++
    " (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => " ++ r ++ ".Array_Names.Values))" ++
    " and then (for all Slot in 1 .. Result_State.Array_Names.Used => " ++ r ++ ".Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot))" ++
    " and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => " ++ k.newCells r ++ "))")

private theorem runtimePost_render (k : Kind) (name : String) :
    k.runtimePost name = expectedTokens (runtimePostText k name) := rfl

def integerModelPostTokens : List String :=
  [
    "valid_state", "(", "text", ",", "array_values_model", "'", "result", ")", "and", "then", "(",
    "if", "array_values_model", "'", "result", ".", "position", "/=", "0", "then",
    "array_values_model", "'", "result", ".", "position", ">=", "position", "and", "then",
    "array_values_model", "'", "result", "=", "(", "result_state", "with", "delta", "position", "=>",
    "array_values_model", "'", "result", ".", "position", ",", "direct_callees", "=>",
    "array_values_model", "'", "result", ".", "direct_callees", ",", "direct_uses", "=>", "names",
    ".", "with_validity_query", "(", "result_state", ".", "direct_uses", ",", "array_values_model",
    "'", "result", ".", "direct_uses", "(", "names", ".", "validity_call", ")", ")", ",",
    "array_names", "=>", "(", "result_state", ".", "array_names", "with", "delta", "used", "=>",
    "source_state", ".", "array_names", ".", "used", "+", "length", ",", "values", "=>",
    "array_values_model", "'", "result", ".", "array_names", ".", "values", ")", ")", "and", "then",
    "(", "for", "all", "slot", "in", "1", "..", "result_state", ".", "array_names", ".", "used",
    "=>", "array_values_model", "'", "result", ".", "array_names", ".", "values", "(", "slot", ")",
    "=", "result_state", ".", "array_names", ".", "values", "(", "slot", ")", ")", "and", "then",
    "(", "for", "all", "slot", "in", "result_state", ".", "array_names", ".", "used", "+", "1", "..",
    "source_state", ".", "array_names", ".", "used", "+", "length", "=>", "not", "scalars", ".",
    "is_empty", "(", "array_values_model", "'", "result", ".", "array_names", ".", "values", "(",
    "slot", ")", ")", "and", "then", "array_values_model", "'", "result", ".", "array_names", ".",
    "values", "(", "slot", ")", ".", "lower", ">=", "component_bounds", ".", "lower", "and", "then",
    "array_values_model", "'", "result", ".", "array_names", ".", "values", "(", "slot", ")", ".",
    "upper", "<=", "component_bounds", ".", "upper", ")", ")"]

private theorem integer_model_post_text :
    runtimePostText Kind.integer Kind.integer.model = "Valid_State (Text, array_values_model'Result) and then (if array_values_model'Result.Position /= 0 then array_values_model'Result.Position >= Position and then array_values_model'Result = (Result_State with delta Position => array_values_model'Result.Position, Direct_Callees => array_values_model'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, array_values_model'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => array_values_model'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => array_values_model'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => not Scalars.Is_Empty (array_values_model'Result.Array_Names.Values (Slot)) and then array_values_model'Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower and then array_values_model'Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper))" := by
  kernel_exact (Eq.refl "Valid_State (Text, array_values_model'Result) and then (if array_values_model'Result.Position /= 0 then array_values_model'Result.Position >= Position and then array_values_model'Result = (Result_State with delta Position => array_values_model'Result.Position, Direct_Callees => array_values_model'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, array_values_model'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => array_values_model'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => array_values_model'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => not Scalars.Is_Empty (array_values_model'Result.Array_Names.Values (Slot)) and then array_values_model'Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower and then array_values_model'Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper))")

theorem integer_model_post : Kind.integer.runtimePost Kind.integer.model = integerModelPostTokens :=
  (runtimePost_render Kind.integer Kind.integer.model).trans
    ((congrArg expectedTokens integer_model_post_text).trans leaf_91)

def integerExecutablePostTokens : List String :=
  [
    "valid_state", "(", "text", ",", "array_values_at", "'", "result", ")", "and", "then", "(", "if",
    "array_values_at", "'", "result", ".", "position", "/=", "0", "then", "array_values_at", "'",
    "result", ".", "position", ">=", "position", "and", "then", "array_values_at", "'", "result",
    "=", "(", "result_state", "with", "delta", "position", "=>", "array_values_at", "'", "result",
    ".", "position", ",", "direct_callees", "=>", "array_values_at", "'", "result", ".",
    "direct_callees", ",", "direct_uses", "=>", "names", ".", "with_validity_query", "(",
    "result_state", ".", "direct_uses", ",", "array_values_at", "'", "result", ".", "direct_uses",
    "(", "names", ".", "validity_call", ")", ")", ",", "array_names", "=>", "(", "result_state", ".",
    "array_names", "with", "delta", "used", "=>", "source_state", ".", "array_names", ".", "used",
    "+", "length", ",", "values", "=>", "array_values_at", "'", "result", ".", "array_names", ".",
    "values", ")", ")", "and", "then", "(", "for", "all", "slot", "in", "1", "..", "result_state",
    ".", "array_names", ".", "used", "=>", "array_values_at", "'", "result", ".", "array_names", ".",
    "values", "(", "slot", ")", "=", "result_state", ".", "array_names", ".", "values", "(", "slot",
    ")", ")", "and", "then", "(", "for", "all", "slot", "in", "result_state", ".", "array_names",
    ".", "used", "+", "1", "..", "source_state", ".", "array_names", ".", "used", "+", "length",
    "=>", "not", "scalars", ".", "is_empty", "(", "array_values_at", "'", "result", ".",
    "array_names", ".", "values", "(", "slot", ")", ")", "and", "then", "array_values_at", "'",
    "result", ".", "array_names", ".", "values", "(", "slot", ")", ".", "lower", ">=",
    "component_bounds", ".", "lower", "and", "then", "array_values_at", "'", "result", ".",
    "array_names", ".", "values", "(", "slot", ")", ".", "upper", "<=", "component_bounds", ".",
    "upper", ")", ")"]

private theorem integer_executable_post_text :
    runtimePostText Kind.integer Kind.integer.executable = "Valid_State (Text, array_values_at'Result) and then (if array_values_at'Result.Position /= 0 then array_values_at'Result.Position >= Position and then array_values_at'Result = (Result_State with delta Position => array_values_at'Result.Position, Direct_Callees => array_values_at'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, array_values_at'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => array_values_at'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => array_values_at'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => not Scalars.Is_Empty (array_values_at'Result.Array_Names.Values (Slot)) and then array_values_at'Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower and then array_values_at'Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper))" := by
  kernel_exact (Eq.refl "Valid_State (Text, array_values_at'Result) and then (if array_values_at'Result.Position /= 0 then array_values_at'Result.Position >= Position and then array_values_at'Result = (Result_State with delta Position => array_values_at'Result.Position, Direct_Callees => array_values_at'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, array_values_at'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => array_values_at'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => array_values_at'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => not Scalars.Is_Empty (array_values_at'Result.Array_Names.Values (Slot)) and then array_values_at'Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower and then array_values_at'Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper))")

theorem integer_executable_post : Kind.integer.runtimePost Kind.integer.executable = integerExecutablePostTokens :=
  (runtimePost_render Kind.integer Kind.integer.executable).trans
    ((congrArg expectedTokens integer_executable_post_text).trans leaf_92)

def booleanModelPostTokens : List String :=
  [
    "valid_state", "(", "text", ",", "boolean_array_values_model", "'", "result", ")", "and", "then",
    "(", "if", "boolean_array_values_model", "'", "result", ".", "position", "/=", "0", "then",
    "boolean_array_values_model", "'", "result", ".", "position", ">=", "position", "and", "then",
    "boolean_array_values_model", "'", "result", "=", "(", "result_state", "with", "delta",
    "position", "=>", "boolean_array_values_model", "'", "result", ".", "position", ",",
    "direct_callees", "=>", "boolean_array_values_model", "'", "result", ".", "direct_callees", ",",
    "direct_uses", "=>", "names", ".", "with_validity_query", "(", "result_state", ".",
    "direct_uses", ",", "boolean_array_values_model", "'", "result", ".", "direct_uses", "(",
    "names", ".", "validity_call", ")", ")", ",", "array_names", "=>", "(", "result_state", ".",
    "array_names", "with", "delta", "used", "=>", "source_state", ".", "array_names", ".", "used",
    "+", "length", ",", "values", "=>", "boolean_array_values_model", "'", "result", ".",
    "array_names", ".", "values", ")", ")", "and", "then", "(", "for", "all", "slot", "in", "1",
    "..", "result_state", ".", "array_names", ".", "used", "=>", "boolean_array_values_model", "'",
    "result", ".", "array_names", ".", "values", "(", "slot", ")", "=", "result_state", ".",
    "array_names", ".", "values", "(", "slot", ")", ")", "and", "then", "(", "for", "all", "slot",
    "in", "result_state", ".", "array_names", ".", "used", "+", "1", "..", "source_state", ".",
    "array_names", ".", "used", "+", "length", "=>", "boolean_array_values_model", "'", "result",
    ".", "array_names", ".", "values", "(", "slot", ")", "=", "(", "0", ",", "0", ")", ")", ")"]

private theorem boolean_model_post_text :
    runtimePostText Kind.boolean Kind.boolean.model = "Valid_State (Text, boolean_array_values_model'Result) and then (if boolean_array_values_model'Result.Position /= 0 then boolean_array_values_model'Result.Position >= Position and then boolean_array_values_model'Result = (Result_State with delta Position => boolean_array_values_model'Result.Position, Direct_Callees => boolean_array_values_model'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, boolean_array_values_model'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => boolean_array_values_model'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => boolean_array_values_model'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => boolean_array_values_model'Result.Array_Names.Values (Slot) = (0, 0)))" := by
  kernel_exact (Eq.refl "Valid_State (Text, boolean_array_values_model'Result) and then (if boolean_array_values_model'Result.Position /= 0 then boolean_array_values_model'Result.Position >= Position and then boolean_array_values_model'Result = (Result_State with delta Position => boolean_array_values_model'Result.Position, Direct_Callees => boolean_array_values_model'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, boolean_array_values_model'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => boolean_array_values_model'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => boolean_array_values_model'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => boolean_array_values_model'Result.Array_Names.Values (Slot) = (0, 0)))")

theorem boolean_model_post : Kind.boolean.runtimePost Kind.boolean.model = booleanModelPostTokens :=
  (runtimePost_render Kind.boolean Kind.boolean.model).trans
    ((congrArg expectedTokens boolean_model_post_text).trans leaf_93)

def booleanExecutablePostTokens : List String :=
  [
    "valid_state", "(", "text", ",", "boolean_array_values_at", "'", "result", ")", "and", "then",
    "(", "if", "boolean_array_values_at", "'", "result", ".", "position", "/=", "0", "then",
    "boolean_array_values_at", "'", "result", ".", "position", ">=", "position", "and", "then",
    "boolean_array_values_at", "'", "result", "=", "(", "result_state", "with", "delta", "position",
    "=>", "boolean_array_values_at", "'", "result", ".", "position", ",", "direct_callees", "=>",
    "boolean_array_values_at", "'", "result", ".", "direct_callees", ",", "direct_uses", "=>",
    "names", ".", "with_validity_query", "(", "result_state", ".", "direct_uses", ",",
    "boolean_array_values_at", "'", "result", ".", "direct_uses", "(", "names", ".", "validity_call",
    ")", ")", ",", "array_names", "=>", "(", "result_state", ".", "array_names", "with", "delta",
    "used", "=>", "source_state", ".", "array_names", ".", "used", "+", "length", ",", "values",
    "=>", "boolean_array_values_at", "'", "result", ".", "array_names", ".", "values", ")", ")",
    "and", "then", "(", "for", "all", "slot", "in", "1", "..", "result_state", ".", "array_names",
    ".", "used", "=>", "boolean_array_values_at", "'", "result", ".", "array_names", ".", "values",
    "(", "slot", ")", "=", "result_state", ".", "array_names", ".", "values", "(", "slot", ")", ")",
    "and", "then", "(", "for", "all", "slot", "in", "result_state", ".", "array_names", ".", "used",
    "+", "1", "..", "source_state", ".", "array_names", ".", "used", "+", "length", "=>",
    "boolean_array_values_at", "'", "result", ".", "array_names", ".", "values", "(", "slot", ")",
    "=", "(", "0", ",", "0", ")", ")", ")"]

private theorem boolean_executable_post_text :
    runtimePostText Kind.boolean Kind.boolean.executable = "Valid_State (Text, boolean_array_values_at'Result) and then (if boolean_array_values_at'Result.Position /= 0 then boolean_array_values_at'Result.Position >= Position and then boolean_array_values_at'Result = (Result_State with delta Position => boolean_array_values_at'Result.Position, Direct_Callees => boolean_array_values_at'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, boolean_array_values_at'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => boolean_array_values_at'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => boolean_array_values_at'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => boolean_array_values_at'Result.Array_Names.Values (Slot) = (0, 0)))" := by
  kernel_exact (Eq.refl "Valid_State (Text, boolean_array_values_at'Result) and then (if boolean_array_values_at'Result.Position /= 0 then boolean_array_values_at'Result.Position >= Position and then boolean_array_values_at'Result = (Result_State with delta Position => boolean_array_values_at'Result.Position, Direct_Callees => boolean_array_values_at'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, boolean_array_values_at'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => boolean_array_values_at'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => boolean_array_values_at'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => boolean_array_values_at'Result.Array_Names.Values (Slot) = (0, 0)))")

theorem boolean_executable_post : Kind.boolean.runtimePost Kind.boolean.executable = booleanExecutablePostTokens :=
  (runtimePost_render Kind.boolean Kind.boolean.executable).trans
    ((congrArg expectedTokens boolean_executable_post_text).trans leaf_94)

def integerCellTokens : List String :=
  [
    "not", "scalars", ".", "is_empty", "(", "result", ".", "array_names", ".", "values", "(", "slot",
    ")", ")", "and", "then", "result", ".", "array_names", ".", "values", "(", "slot", ")", ".",
    "lower", ">=", "component_bounds", ".", "lower", "and", "then", "result", ".", "array_names",
    ".", "values", "(", "slot", ")", ".", "upper", "<=", "component_bounds", ".", "upper"]

private theorem integer_cells_text : Kind.integer.newCells "Result" = "not Scalars.Is_Empty (Result.Array_Names.Values (Slot)) and then Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower and then Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper" := by
  kernel_exact (Eq.refl "not Scalars.Is_Empty (Result.Array_Names.Values (Slot)) and then Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower and then Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper")

theorem integer_cells : expectedTokens (Kind.integer.newCells "Result") = integerCellTokens :=
  (congrArg expectedTokens integer_cells_text).trans leaf_95

def booleanCellTokens : List String :=
  [
    "result", ".", "array_names", ".", "values", "(", "slot", ")", "=", "(", "0", ",", "0", ")"]

private theorem boolean_cells_text : Kind.boolean.newCells "Result" = "Result.Array_Names.Values (Slot) = (0, 0)" := by
  kernel_exact (Eq.refl "Result.Array_Names.Values (Slot) = (0, 0)")

theorem boolean_cells : expectedTokens (Kind.boolean.newCells "Result") = booleanCellTokens :=
  (congrArg expectedTokens boolean_cells_text).trans leaf_96

end Silver.ScalarFunctions.Initializers.NativeArrayModels.SourceNormalization
