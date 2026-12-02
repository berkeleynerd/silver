module

public import Silver.ScalarOutputAssignmentBodies

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Assignments.Native.CurrentSource
open SourceBridge

def modelName : Kind → String
  | .integer => "scalar_assignment_model"
  | .boolean => "boolean_assignment_model"

/-- Render the native Static model from the runtime tree's guards and fields.
The Integer model spells its value-table update as a nested record delta.
The current scanner interprets Body.execute, not a separate model evaluator;
the complete native Static contract supplies runtime/model equality. -/
def modelField (kind : Kind) : Field → List String
  | .bounds => expectedTokens
    "Facts => (Scan.Facts with delta Values => (Scan.Facts.Values with delta Target => Value.Bounds))"
  | field => field.place ++ ["=>"] ++ Field.value kind field

def modelDeclarations (kind : Kind) : List String :=
  expectedTokens "declare First : constant Literal_Position := Skip_At (Text, Scan.Position); After : constant Literal_Position := Name_After (Text, First);" ++
  (match kind with
    | .integer => expectedTokens
      "Target : constant Scalar_Expressions.Binding_Count := Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After); Value : constant Scalar_Expressions.Expression_Result := Read_Scalar_In_Flow (Text, Context, Take_Token (Text, After, Assignment), Scan.Facts, Catalog => Catalog);"
    | .boolean => expectedTokens
      "Target : constant Boolean_Count := Boolean_Target (Text, Context, Scan.Position); Value : constant Condition_Result (Scan.Count) := Condition_Model (Text, Context, Take_Token (Text, After, Assignment), Scan.Facts, Catalog => Catalog);") ++
  expectedTokens "begin"

def modelBody (tree : Body) : List String :=
  modelDeclarations tree.kind ++ ["(", "if"] ++
  List.intercalate ["or", "else"] (tree.tests.map (Guard.render tree.kind)) ++
  expectedTokens "then Invalid_Body_Model (Scan) else (Scan with delta" ++
  List.intercalate [","] (tree.fields.map (modelField tree.kind)) ++ [")", ")"]

def precondition : List String := expectedTokens
  "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog) and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),"

def progress (name : String) : List String :=
  expectedTokens "Valid_Body (Text, Context," ++ [name] ++ expectedTokens "'Result) and then (" ++
  [name] ++ expectedTokens "'Result.Position = 0 or else" ++ [name] ++ expectedTokens "'Result.Position > Scan.Position)"

def modelSpec (kind : Kind) : List String :=
  header ++ expectedTokens "with Ghost => Static, Global => null," ++ precondition ++
  expectedTokens "Post =>" ++ progress (modelName kind)

def runtimeSpec (kind : Kind) : List String :=
  header ++ expectedTokens "with Global => null," ++ precondition ++
  expectedTokens "Post => (Runtime =>" ++ progress kind.name ++ expectedTokens ", Static =>" ++
  [kind.name] ++ expectedTokens "'Result =" ++ [modelName kind] ++
  expectedTokens "(Text, Context, Scan, Catalog))"

end Silver.ScalarFunctions.Occurrence.Mixed.Assignments.Native.CurrentSource
