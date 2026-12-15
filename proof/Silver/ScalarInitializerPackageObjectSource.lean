module

public import Silver.ScalarInitializerPackageObjectNative
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open SourceBridge

/-- Each constructor renders the original commands that its interpreter
executes. Both value branches share the final semicolon/progress check. -/
def Tree.render : Tree → List String
  | .name next => (expectedTokens "if not Packages.Valid_Name (Text, (First, Last)) or else Colon_End = 0 then return Invalid_Package_Object; end if; Result.Name := (First," ++
    expectedTokens "Last); if Local or else Protected_Component then if Protected_Component and then not Package_Name_Fresh (Text, Info, Result.Name, True) then return Invalid_Package_Object; end if; Result.Frame := Hide_Outer (Text, Frame, Info, Result.Name); elsif Package_Name_Fresh (Text, Info, Result.Name) and" ++
    expectedTokens "then New_Name_Allowed (Text, Frame, First, Last, False) then Result.Frame := (Frame with delta Hiding => Hide_Name (Text, Frame.Hiding," ++
    expectedTokens "First, Last)); else return Invalid_Package_Object; end if; if Result.Frame.Position = 0 then return Invalid_Package_Object; end if;") ++ next.render
  | .typed next => (expectedTokens "Result.Constant_Object := Constant_End /= 0; Result.Mark := Package_Type_At (Text, Result.Frame, Info, (if Constant_End = 0 then Colon_End" ++
    expectedTokens "else Constant_End)); if Result.Mark.After = 0 then return Invalid_Package_Object; end if; Constraint := (Result.Mark.After," ++
    expectedTokens "Result.Mark.Bounds); if Result.Mark.Kind = Functions.Integer_Kind then Constraint := Scalar_Constraint_At (Text, Result.Mark.After," ++
    expectedTokens "Result.Frame.Scalar_Names, Result.Mark.Bounds); end if; Result.Mark.Bounds := Constraint.Bounds; Result.Init_First := Skip_At (Text," ++
    expectedTokens "Take_Token (Text, Constraint.After, Assignment)); if Result.Init_First = 0 then return Invalid_Package_Object; end if;") ++ next.render
  | .values next => (expectedTokens "if Result.Mark.Kind = Functions.Integer_Kind then Value := (if Local then Integer_Initializer (Text, Result.Frame, Result.Init_First, First," ++
    expectedTokens "Last, (Catalog with delta Type_Names => Result.Frame.Subtype_Names)) else Read_Integer_Expression (Text, Result.Init_First," ++
    expectedTokens "Result.Frame.Scalar_Names, First, Last, Elaborating => True)); if Value.After = 0 or else Scalars.Is_Empty (Value.Bounds) or else not" ++
    expectedTokens "Included (Value.Bounds, Constraint.Bounds) or else (not Local and then Value.Bounds.Lower /= Value.Bounds.Upper) or else" ++
    expectedTokens "Result.Frame.Scalar_Names.Count = Scalar_Expressions.Max_Bindings then return Invalid_Package_Object; end if; Result.Init_After :=" ++
    expectedTokens "Value.After; Result.Reads := Value.Reads.State_Reads; Result.Frame.Direct_Callees := Packages.Union_Callees (Frame.Direct_Callees, Value.Reads.Direct_Callees); Result.Initial_Bounds := Value.Bounds; Result.Frame.Scalar_Names :=" ++
    expectedTokens "Scalar_Expressions.Append (Result.Frame.Scalar_Names, (First, Last, Value.Bounds, Constant_End /= 0 and then Value.Static," ++
    expectedTokens "Constraint.Bounds, Constant_End = 0, 0, 0)); else if Local then declare Context : constant Body_Context := Initialization_Context" ++
    expectedTokens "(Result.Frame, First, Last); Value : Condition_Result (Context.Scalar_Names.Count); begin Read_Condition_Into (Text, Context," ++
    expectedTokens "Result.Init_First, Initial_Flow (Context), Value, Result.Frame.Array_Names.Values, (Catalog with delta Type_Names =>" ++
    expectedTokens "Result.Frame.Subtype_Names)); After := Value.After; Result.Reads := Value.Reads.State_Reads; Result.Frame.Direct_Callees := Packages.Union_Callees (Frame.Direct_Callees, Value.Reads.Direct_Callees); end; else After := Boolean_Initializer" ++
    expectedTokens "(Text, Result.Frame, Result.Init_First, First, Last, No_Functions).After; end if; if After = 0 or else Result.Frame.Boolean_Names.Count =" ++
    expectedTokens "Max_Boolean_Bindings then return Invalid_Package_Object; end if; if not Local then Flag := Static_Boolean_At (Text, Result.Frame," ++
    expectedTokens "Result.Init_First); if Flag.After /= After then return Invalid_Package_Object; end if; Result.Boolean_Value := Flag.Value; end if;" ++
    expectedTokens "Result.Init_After := After; Result.Initial_Bounds := Scalars.Singleton (if Result.Boolean_Value then 1 else 0);" ++
    expectedTokens "Result.Frame.Boolean_Names.Count := Result.Frame.Boolean_Names.Count + 1; Result.Frame.Boolean_Names.Items" ++
    expectedTokens "(Result.Frame.Boolean_Names.Count) := (First, Last, Constant_End = 0, 0, 0, not Local, Result.Boolean_Value); end if;") ++ next.render
  | .finished => (expectedTokens "Result.Frame.Position := Take_Token (Text, Result.Init_After, Semicolon); if Result.Frame.Position <= Frame.Position then return" ++
    expectedTokens "Invalid_Package_Object; end if; return Result; end Package_Object_At;")

def headerTokens := (expectedTokens "(Text : String; Frame : Parser_State; Info : Packages.Metadata; Local : Boolean := False; Catalog : Function_Catalog := No_Functions; Protected_Component : Boolean := False) return" ++
    expectedTokens "Package_Object_Result with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_State (Text," ++
    expectedTokens "Frame) and then Valid_Function_Catalog (Text, Catalog), Post => Valid_State (Text, Package_Object_At'Result.Frame) and then Packages.Within" ++
    expectedTokens "(Package_Object_At'Result.Reads, Catalog.Library_Info.State_Count) and then (if not Local or else Package_Object_At'Result.Frame.Position =" ++
    expectedTokens "0 then Package_Object_At'Result.Reads = Packages.Empty_State_Set) and then Package_Object_At'Result.Init_First <= Text'Last + 1 and then" ++
    expectedTokens "Package_Object_At'Result.Init_After <= Text'Last + 1 and then (Package_Object_At'Result.Frame.Position = 0 or else" ++
    expectedTokens "Package_Object_At'Result.Frame.Position > Frame.Position)")

def objectRecord := (expectedTokens "record Frame : Parser_State := Invalid_State; Name : Packages.Name_Span := Packages.No_Name; Mark : Package_Type_Result :=" ++
    expectedTokens "Invalid_Package_Type; Init_First, Init_After : Literal_Position := 0; Initial_Bounds : Scalars.Interval := Scalars.Empty; Reads :" ++
    expectedTokens "Packages.State_Set := Packages.Empty_State_Set; Constant_Object, Boolean_Value : Boolean := False; end record")

def bodyTokens := (expectedTokens "First : constant Literal_Position := Skip_At (Text, Frame.Position); Last : constant Literal_Position := Name_After (Text, First); Colon_End" ++
    expectedTokens ": constant Literal_Position := Take_Token (Text, Last, Colon); Constant_End : constant Literal_Position := Take_Token (Text, Colon_End," ++
    expectedTokens "Constant_Keyword); Result : Package_Object_Result; Constraint : Scalar_Constraint_Result; Value : Scalar_Expressions.Expression_Result; Flag" ++
    expectedTokens ": Static_Boolean_Result; After : Literal_Position; begin") ++ implementation.render

structure Checked (tokens : List String) : Prop where
  header : functionHeader "package_object_at" "is" tokens = some headerTokens
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "package_object_at" tokens = some bodyTokens
  record : Silver.Lexical.SourceBridge.recordDeclaration "package_object_result" tokens = some objectRecord
  invalid : Source.declaration "invalid_package_object" tokens = some
    (expectedTokens "constant Package_Object_Result := (others => <>)")

end Silver.ScalarFunctions.Initializers.PackageObjectNative
