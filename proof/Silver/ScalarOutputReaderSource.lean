module

public import Silver.ScalarOutputReaderBodies

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader
open SourceBridge

inductive Helper | primary | factor | term | expression | fold | tailModel
  deriving DecidableEq, Repr

def Helper.name : Helper → String
  | .primary => "read_primary" | .factor => "read_factor" | .term => "read_term"
  | .expression => "read_integer_expression" | .fold => "fold_step" | .tailModel => "tail_model"

def Helper.body : Helper → Body
  | .primary => primaryBody | .factor => factorBody | .term => termBody
  | .expression => expressionBody | .fold => foldBody | .tailModel => tailModelBody

def positionalFormals : List String :=
  expectedTokens "(Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;"

def tailFormals : List String :=
  expectedTokens "(Text : String; Value : Scalar_Expressions.Expression_Result; Level : Precedence; Names : Scalar_Expressions.Environment;"

def tableFormals : List String :=
  expectedTokens "Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata; Initials : Array_Bindings.Element_Array; Elaborating : Boolean; Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count;"

def executionFormals (defaults : Bool) : List String :=
  (if defaults then expectedTokens "Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions; Watch : Watched_Object := No_Watched_Object)"
   else expectedTokens "Exec_Context : Body_Context; Catalog : Function_Catalog; Watch : Watched_Object)") ++
    expectedTokens "return Scalar_Expressions.Expression_Result"

def expressionFormals : List String :=
  expectedTokens "Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0; Allow_Sign : Boolean := True; Arrays : Silver_Array_Bindings.Metadata := Silver_Array_Bindings.Empty_Metadata; Initials : Silver_Array_Bindings.Element_Array := Silver_Array_Bindings.Empty_Values; Elaborating : Boolean := False; Array_Reads : Scalar_Expressions.Array_Read_Mode := Scalar_Expressions.All_Elements; Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;"

def Helper.header : Helper → List String
  | .primary | .factor | .term => positionalFormals ++ tableFormals ++ executionFormals true
  | .expression => positionalFormals ++ expressionFormals ++ executionFormals true
  | .fold => tailFormals ++ tableFormals ++ executionFormals false
  | .tailModel => tailFormals ++ tableFormals ++ executionFormals true

/-- Both extractors require a unique declaration of the selected form. The
complete implementation header includes every propagated parameter and default.
The bodies render the same typed trees whose denotations retain all effects. -/
structure Checked (tokens : List String) : Prop where
  precedence : typeDeclaration "precedence" tokens = some (expectedTokens "(Adding, Multiplying)")
  header : ∀ helper : Helper, functionHeader helper.name "is" tokens = some helper.header
  implementation : ∀ helper : Helper, qualifiedExpressionBody helper.name tokens = some helper.body.render

end Silver.ScalarExpression.Native.OutputReader
