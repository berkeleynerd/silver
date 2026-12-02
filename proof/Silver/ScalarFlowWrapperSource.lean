module

public import Silver.ScalarOutputTextContracts

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers
open Compose SourceBridge NativeText

/-! Current flow wrappers retain the original context, catalogue, policy and
storage arguments. The scalar body separates its ghost overlay assertion from
the executed forwarding call; its interpretation uses that same call. Older
materialized-overlay models remain conditional on their own refinements. -/

def scalarHeader : List String := expectedTokens
  "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0; Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values; Array_Reads : Scalar_Expressions.Array_Read_Mode := Scalar_Expressions.All_Elements; Catalog : Function_Catalog := No_Functions; Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result"

def scalarCall : List String := expectedTokens
  "Read_Integer_Expression (Text, Position, Context.Scalar_Names, Mask_First, Mask_After, Arrays => Context.Array_Names, Initials => Initials, Elaborating => Context.Elaborating, Array_Reads => Array_Reads, Facts => Facts, Declaration_Count => Context.Declaration_Count, Exec_Context => Context, Catalog => Catalog, Watch => Watch)"

def scalarOuter (rhs : List String) : List String :=
  expectedTokens "Overlay : constant Scalar_Expressions.Environment := Reading_Names (Context, Facts) with Ghost => Static; begin pragma Assert (Static => (for all Index in Scalar_Expressions.Binding_Index => Overlay.Items (Index) = Scalar_Binding_At (Context.Scalar_Names, Facts, Context.Declaration_Count, Index))); return" ++
  rhs ++ expectedTokens "; end Read_Scalar_In_Flow;"

def scalarSpecification : List String := scalarHeader ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Flow (Context, Facts) and then Position <= Text'Last + 1 and then Valid_Name_State (Text, Mask_First, Mask_After), Post => (Runtime => Read_Scalar_In_Flow'Result.After = 0 or else (Read_Scalar_In_Flow'Result.After in Position + 1 .. Text'Last + 1 and then Read_Scalar_In_Flow'Result.Operands > 0), Static => Read_Scalar_In_Flow'Result =" ++
  scalarCall ++ expectedTokens
  "and then Valid_Result_Reads (Catalog, Watch, Read_Scalar_In_Flow'Result.After, Read_Scalar_In_Flow'Result.Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 21)"

structure Checked (tokens : List String) : Prop where
  integerTypeWord : Source.declaration "integer_type_word" tokens =
    some (expectedTokens "constant String := \"integer\"")
  scalarDeclaration : functionHeader "read_scalar_in_flow" ";" tokens = some scalarSpecification
  scalarImplementation : functionHeader "read_scalar_in_flow" "is" tokens = some scalarHeader
  scalarBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_scalar_in_flow" tokens =
    some (scalarOuter scalarCall)
  stringDeclaration : functionHeader "read_string_in_flow" ";" tokens = some Contracts.flowSpecification
  stringImplementation : functionHeader "read_string_in_flow" "is" tokens = some ValueAtom.flowHeader
  stringBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_string_in_flow" tokens =
    some ValueAtom.flowBody

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers
