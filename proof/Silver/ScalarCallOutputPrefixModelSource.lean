module

public import Silver.ScalarCallOutputPrefixModel

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model
open Compose SourceBridge

def stepSignature := expectedTokens
  "(Text : String; Read_Frame, Frame : Parser_State; Parameter : Procedures.Formal; Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog) return Parser_State"

def stepDeclaration := stepSignature ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, Read_Frame) and then Valid_State (Text, Frame) and then Declaration_Count <= Read_Frame.Scalar_Names.Count and then Parameter.First > 0 and then Valid_Name_State (Text, Parameter.First, Parameter.After) and then not Scalars.Is_Empty (Parameter.Bounds), Post => Valid_State (Text, Procedure_Prefix_Step'Result) and then (Procedure_Prefix_Step'Result.Position = 0 or else (Procedure_Prefix_Step'Result.Position > Frame.Position and then Procedure_Prefix_Step'Result.Functions = Frame.Functions and then Procedure_Prefix_Step'Result.Procedures = Frame.Procedures and then Procedure_Prefix_Step'Result.First_Procedure_Parameter = Frame.First_Procedure_Parameter and then Procedure_Prefix_Step'Result.Scalar_Names.Count >= Frame.Scalar_Names.Count))"

def signature := expectedTokens
  "(Text : String; Read_Frame, Frame : Parser_State; Index : Procedure_Parameter_Cursor; Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog) return Parser_State"

def declaration := signature ++ expectedTokens
  "with Ghost => Static, Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, Read_Frame) and then Valid_State (Text, Frame) and then Declaration_Count <= Read_Frame.Scalar_Names.Count and then Index <= Frame.Procedures.Parameter_Count + 1, Post => Valid_State (Text, Procedure_Prefix_Model'Result) and then (Procedure_Prefix_Model'Result.Position = 0 or else (Procedure_Prefix_Model'Result.Position >= Frame.Position and then Procedure_Prefix_Model'Result.Functions = Frame.Functions and then Procedure_Prefix_Model'Result.Procedures = Frame.Procedures and then Procedure_Prefix_Model'Result.Scalar_Names.Count >= Frame.Scalar_Names.Count)), Subprogram_Variant => (Decreases => Procedures.Max_Formals + 1 - Index)"

/-- The physical step and loop have separate executable body checks. These
fields retain the step's entire contract and the ghost callee selected by
the loop's Static postcondition and invariant. -/
structure Checked (tokens : List String) : Prop where
  stepSpec : functionHeader "procedure_prefix_step" ";" tokens = some stepDeclaration
  modelSpec : functionHeader "procedure_prefix_model" ";" tokens = some declaration
  modelImpl : functionHeader "procedure_prefix_model" "is" tokens = some signature
  modelBody : expressionDeclaration "procedure_prefix_model" tokens = some (implementation.render, [])

theorem Checked.meaning {tokens} (source : Checked tokens) (file : OriginalFile)
    (readFrame frame : ParserState) (index count : Nat) (catalog : Visibility.Catalog)
    (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    ∃ tree : Body, expressionDeclaration "procedure_prefix_model" tokens = some (tree.render, []) ∧
      read file readFrame frame index count catalog bodies lengths =
        tree.eval (fun r f formal n c => nativeStep file r f formal n c bodies lengths)
          (fun r f i n c => read file r f i n c bodies lengths) readFrame frame index count catalog :=
  ⟨implementation, source.modelBody, body_equation file readFrame frame index count catalog bodies lengths⟩

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model
