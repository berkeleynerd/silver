module

public import Silver.ScalarWorkerInspectNative
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects
namespace StaticTasks.InspectNative
open Silver.SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def reject (condition : List String) : List String :=
  ["if"] ++ condition ++ ["then", "return", "no_tasks", ";", "end", "if", ";"]

def frameGuard (text : String) : List String :=
  reject (expectedTokens "Frame.Position = 0 or else not Valid_State (" ++ [text, ",", "frame", ")"])

def requireFrame := reject (expectedTokens "Frame.Position = 0")

def requireRows (name : String) := reject [name, ".", "count", "=", "0"]

def metadataGuard := expectedTokens "not Packages.Complete_Metadata (Text, Info)"

/-- The exact prefix and non-scalar suffix of the declaration command.
The dispatch is inserted only between these two phrases. -/
def readProtected : List String :=
  expectedTokens "declare Spec : constant String := Units.Prefix (Sources, Units.Package_Specification);" ++
  expectedTokens "First : constant Literal_Position := Skip_At (Spec, Package_Word (Spec, 1, \"package\"));" ++
  expectedTokens "Last : constant Literal_Position := Name_After (Spec, First); begin" ++
  reject (expectedTokens "not Package_Name_Allowed (Spec, (First, Last))") ++
  expectedTokens "Info.Name_First := First; Info.Name_After := Last; Frame := (Initial_State with delta" ++
  expectedTokens "Position => Spark_Pragma_After (Spec, Take_Token (Spec, Last, Is_Keyword))," ++
  expectedTokens "Package_First => First, Package_After => Last);" ++
  frameGuard "spec" ++ expectedTokens "Protected_Spec_At (Spec, Frame, Info);" ++ requireFrame

def readStaticNames : List String :=
  expectedTokens "Declared := Silver_Static_Tasks.Declarations (Spec, Frame.Position, Info);" ++
  requireRows "declared" ++ ["end", ";"]

/-- The renderer follows the command boundaries of the continuation
interpreter. In particular each failed call returns immediately, including
each charge and both partial in-out updates of Frame and Info. -/
def Command.render : {i j : Phase} → Command i j → List String
  | _, _, .charge =>
    expectedTokens "Info : Packages.Metadata := Packages.Empty_Metadata; Frame : Parser_State;" ++
    expectedTokens "Declared, Workers : Silver_Static_Tasks.Topology;" ++
    expectedTokens "Remaining : Concatenation_Count := Max_Concatenations; Charged : Boolean; begin" ++
    reject (expectedTokens "not Units.Valid (Sources) or else not Allowed_Source (Sources.Pool (1 .. Sources.Used))") ++
    expectedTokens "for Unit in Units.Unit_Kind loop" ++
    expectedTokens "Charge_Unit (Normalized (Units.Unit_Source (Sources, Unit)), Remaining, Charged);" ++
    reject ["not", "charged"] ++ expectedTokens "end loop; Info.Units := Sources.Units;"
  | _, _, .declareWorkers => readProtected ++ readStaticNames
  | _, _, .completeWorkers =>
    expectedTokens "declare Impl : constant String := Units.Prefix (Sources, Units.Package_Body);" ++
    expectedTokens "Start : constant Cursor := Sources.Units (Units.Package_Body).First;" ++
    expectedTokens "Header : constant Cursor := Silver_Static_Tasks.Task_Context (Impl, Start);" ++
    expectedTokens "First : constant Literal_Position := Skip_At (Impl," ++
    expectedTokens "Package_Word (Impl, Package_Word (Impl, Header, \"package\"), \"body\"));" ++
    expectedTokens "Last : constant Literal_Position := Name_After (Impl, First); begin" ++
    reject (expectedTokens "not Valid_State (Impl, Frame)" ++
      expectedTokens "or else not Packages.Same_Name (Impl, (First, Last), (Info.Name_First, Info.Name_After))") ++
    expectedTokens "Info.IO_Loaded := False;" ++
    expectedTokens "Info.Body_Name_First := First; Info.Body_Name_After := Last; Frame.Context_First := Start;" ++
    expectedTokens "Frame.Position := Spark_Pragma_After (Impl, Take_Token (Impl, Last, Is_Keyword));" ++
    frameGuard "impl" ++ expectedTokens "Protected_Body_At (Impl, Frame, Info);" ++ requireFrame ++
    expectedTokens "Workers := Silver_Static_Tasks.Completions (Impl, Frame.Position, Info, Declared, Header /= Start);"
  | _, _, .finish =>
    requireRows "workers" ++ ["end", ";"] ++
    expectedTokens "for I in 1 .. Info.Protected_Routine_Count loop" ++
    reject (expectedTokens "(for all J in 1 .. Workers.Count => Workers.Items (J).Target /= I)") ++
    expectedTokens "end loop; declare Text : constant String := Sources.Pool (1 .. Sources.Used); begin" ++
    reject metadataGuard ++
    expectedTokens "Info.Main_Name := Task_Main (Text, Sources.Units (Units.Main_Body).First," ++
    expectedTokens "(Info.Name_First, Info.Name_After));" ++
    reject (expectedTokens "Info.Units /= Sources.Units or else not Packages.Has_Main_Declaration (Text, Info)" ++
      ["or", "else"] ++ metadataGuard ++
      expectedTokens "or else not Valid_Task_Entries (Text, Info)") ++ ["end", ";"]

def Program.render : {i : Phase} → Program i → List String
  | _, .done => expectedTokens "return (Workers, Info); end Inspect_Tasks;"
  | _, .step cmd rest => cmd.render ++ rest.render

end StaticTasks.InspectNative

namespace ScalarWorkers.InspectNative
open Silver.SourceBridge (expectedTokens functionHeader expressionDeclaration)
open Silver.Compose.BooleanDeclarationNative.SourceChecks (ordinaryFunction)
open StaticTasks.InspectNative (reject requireRows frameGuard requireFrame metadataGuard)

def booleanHeader : List String :=
  expectedTokens "(Text : String; Info : Packages.Metadata) return Boolean"

def booleanContract : List String :=
  expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length"

def inspectHeader : List String :=
  expectedTokens "(Sources : Units.Bundle; Outer : Parser_State; Protected_Info : Packages.Metadata)" ++
  expectedTokens "return Task_Inventory with Global => null, Pre => Units.Valid (Sources)," ++
  expectedTokens "Post => (if Inspect_Scalar_Tasks'Result.Workers.Count > 0 then" ++
  expectedTokens "Inspect_Scalar_Tasks'Result.Package_Info.Units = Sources.Units" ++
  expectedTokens "and then Packages.Complete_Metadata" ++
  expectedTokens "(Sources.Pool (1 .. Sources.Used), Inspect_Scalar_Tasks'Result.Package_Info)" ++
  expectedTokens "and then Packages.Has_Main_Declaration" ++
  expectedTokens "(Sources.Pool (1 .. Sources.Used), Inspect_Scalar_Tasks'Result.Package_Info)" ++
  expectedTokens "and then (for all I in 1 .. Inspect_Scalar_Tasks'Result.Workers.Count =>" ++
  expectedTokens "Inspect_Scalar_Tasks'Result.Workers.Items (I).Target in" ++
  expectedTokens "1 .. Inspect_Scalar_Tasks'Result.Package_Info.Protected_Routine_Count))"

def Command.render : {i j : Phase} → Command i j → List String
  | _, _, .declareWorkers =>
    expectedTokens "Info : Packages.Metadata := Protected_Info; Frame : Parser_State := Outer;" ++
    expectedTokens "Declared, Workers : Silver_Static_Tasks.Topology; begin declare" ++
    expectedTokens "Spec : constant String := Units.Prefix (Sources, Units.Package_Specification);" ++
    expectedTokens "Header : Parser_State; begin" ++
    reject (expectedTokens "not Valid_State (Spec, Frame) or else Frame.Position = 0" ++
      expectedTokens "or else Take_Token (Spec, Frame.Position, Function_Keyword) = 0") ++
    expectedTokens "Package_Signature_At (Spec, Frame, Info, False, Header);" ++
    reject (expectedTokens "Header.Position = 0 or else not Scalar_Signatures (Spec, Info)" ++
      expectedTokens "or else not Packages.Valid_Name (Spec, Info.Routines (4).Spec_Name)") ++
    expectedTokens "Frame.Position := Header.Position; Frame.Hiding := Hide_Name (Spec, Frame.Hiding," ++
    expectedTokens "Info.Routines (4).Spec_Name.First, Info.Routines (4).Spec_Name.After);" ++
    expectedTokens "Declared := Silver_Static_Tasks.Scalar_Declarations (Spec, Frame.Position, Info);" ++
    requireRows "declared" ++ ["end", ";"]
  | _, _, .completeWorkers =>
    expectedTokens "declare Impl : constant String := Units.Prefix (Sources, Units.Package_Body);" ++
    expectedTokens "Start : constant Cursor := Sources.Units (Units.Package_Body).First;" ++
    expectedTokens "First : constant Literal_Position := Skip_At (Impl," ++
    expectedTokens "Package_Word (Impl, Package_Word (Impl, Start, \"package\"), \"body\"));" ++
    expectedTokens "Last : constant Literal_Position := Name_After (Impl, First); begin" ++
    reject (expectedTokens "not Valid_State (Impl, Frame)" ++
      expectedTokens "or else not Packages.Same_Name (Impl, (First, Last), (Info.Name_First, Info.Name_After))") ++
    expectedTokens "Info.IO_Loaded := False;" ++
    expectedTokens "Info.Body_Name_First := First; Info.Body_Name_After := Last; Frame.Context_First := Start;" ++
    expectedTokens "Frame.Position := Spark_Pragma_After (Impl, Take_Token (Impl, Last, Is_Keyword));" ++
    frameGuard "impl" ++ expectedTokens "Protected_Body_At (Impl, Frame, Info);" ++ requireFrame ++
    expectedTokens "Package_Completion_At (Impl, Frame, Info);" ++
    reject (expectedTokens "Frame.Position = 0 or else not Scalar_Actions (Impl, Info)") ++
    expectedTokens "Workers := Silver_Static_Tasks.Scalar_Completions (Impl, Frame.Position, Info, Declared);"
  | _, _, .finish =>
    requireRows "workers" ++ ["end", ";"] ++
    expectedTokens "declare Text : constant String := Sources.Pool (1 .. Sources.Used); begin" ++
    reject metadataGuard ++
    expectedTokens "Info.Main_Name := Task_Main (Text, Sources.Units (Units.Main_Body).First," ++
    expectedTokens "(Info.Name_First, Info.Name_After));" ++
    reject (expectedTokens "Info.Units /= Sources.Units or else not Packages.Has_Main_Declaration (Text, Info)" ++
      ["or", "else"] ++ metadataGuard) ++ ["end", ";"]

def Program.render : {i : Phase} → Program i → List String
  | _, .done => expectedTokens "return (Workers, Info); end Inspect_Scalar_Tasks;"
  | _, .step cmd rest => cmd.render ++ rest.render

/-- The charged specification prefix occurs once. The extra return precedes
the original static names and the complete unchanged continuation. -/
def Selection.render (d : Selection) : List String :=
  StaticTasks.InspectNative.Command.charge.render ++ StaticTasks.InspectNative.readProtected ++
  expectedTokens "if Info.Protected_Routine_Count = 3 then" ++
  expectedTokens "return Inspect_Scalar_Tasks (Sources, Frame, Info); end if;" ++
  StaticTasks.InspectNative.readStaticNames ++ d.other.render

/-- Check postfix aspects on the expression function and the complete
headers and named terminators of both ordinary functions. -/
structure Checked (body : List String) : Prop where
  signatureHeader : functionHeader "scalar_signatures" "is" body = some booleanHeader
  signatureBody : expressionDeclaration "scalar_signatures" body = some (signatureBody, booleanContract)
  actionHeader : functionHeader "scalar_actions" "is" body = some (booleanHeader ++ booleanContract)
  actionBody : ordinaryFunction "scalar_actions" body = some actionBody
  scalarHeader : functionHeader "inspect_scalar_tasks" "is" body = some inspectHeader
  scalarBody : ordinaryFunction "inspect_scalar_tasks" body = some selection.scalar.render

end ScalarWorkers.InspectNative
end Silver.Packages.ProtectedObjects
