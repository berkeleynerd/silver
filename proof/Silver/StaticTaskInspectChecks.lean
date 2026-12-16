module

public import Silver.StaticTaskInspectNative
public import Silver.ApplicationEntrySourceChecks
public import Silver.ComposeBooleanDeclarationSource
public import Silver.OutputBodyCertificate
public import Silver.OutputSpecCertificate
import all Init.Data.Repr

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
open Compose PackageBindings ApplicationUnits ApplicationPackageNames ApplicationPackageDeclarations
open Silver.SourceBridge (expectedTokens functionHeader)
open Silver.Compose.BooleanDeclarationNative.SourceChecks (ordinaryFunction)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def signature : List String :=
  expectedTokens "(Sources : Units.Bundle) return Task_Inventory"

def contract : List String :=
  expectedTokens "(Sources : Silver_Application_Units.Bundle) return Task_Inventory with Global => null," ++
  expectedTokens "Post => (if Inspect_Tasks'Result.Workers.Count > 0 then Silver_Application_Units.Valid (Sources)" ++
  expectedTokens "and then Inspect_Tasks'Result.Package_Info.Units = Sources.Units" ++
  expectedTokens "and then Silver_Package_Bindings.Complete_Metadata" ++
  expectedTokens "(Sources.Pool (1 .. Sources.Used), Inspect_Tasks'Result.Package_Info)" ++
  expectedTokens "and then Silver_Package_Bindings.Has_Main_Declaration" ++
  expectedTokens "(Sources.Pool (1 .. Sources.Used), Inspect_Tasks'Result.Package_Info)" ++
  expectedTokens "and then (for all I in 1 .. Inspect_Tasks'Result.Workers.Count =>" ++
  expectedTokens "Inspect_Tasks'Result.Workers.Items (I).Target in" ++
  expectedTokens "1 .. Inspect_Tasks'Result.Package_Info.Protected_Routine_Count))"

def resultType : List String :=
  expectedTokens "record Workers : Silver_Static_Tasks.Topology := Silver_Static_Tasks.Empty;" ++
  expectedTokens "Package_Info : Silver_Package_Bindings.Metadata := Silver_Package_Bindings.Empty_Metadata; end record"

def reject (condition : List String) : List String :=
  ["if"] ++ condition ++ ["then", "return", "no_tasks", ";", "end", "if", ";"]

def frameGuard (text : String) : List String :=
  reject (expectedTokens "Frame.Position = 0 or else not Valid_State (" ++ [text, ",", "frame", ")"])

def requireFrame := reject (expectedTokens "Frame.Position = 0")

def requireRows (name : String) := reject [name, ".", "count", "=", "0"]

def metadataGuard := expectedTokens "not Packages.Complete_Metadata (Text, Info)"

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
  | _, _, .declareWorkers =>
    expectedTokens "declare Spec : constant String := Units.Prefix (Sources, Units.Package_Specification);" ++
    expectedTokens "First : constant Literal_Position := Skip_At (Spec, Package_Word (Spec, 1, \"package\"));" ++
    expectedTokens "Last : constant Literal_Position := Name_After (Spec, First); begin" ++
    reject (expectedTokens "not Package_Name_Allowed (Spec, (First, Last))") ++
    expectedTokens "Info.Name_First := First; Info.Name_After := Last; Frame := (Initial_State with delta" ++
    expectedTokens "Position => Spark_Pragma_After (Spec, Take_Token (Spec, Last, Is_Keyword))," ++
    expectedTokens "Package_First => First, Package_After => Last);" ++
    frameGuard "spec" ++ expectedTokens "Protected_Spec_At (Spec, Frame, Info);" ++ requireFrame ++
    expectedTokens "Declared := Silver_Static_Tasks.Declarations (Spec, Frame.Position, Info);" ++
    requireRows "declared" ++ ["end", ";"]
  | _, _, .completeWorkers =>
    expectedTokens "declare Impl : constant String := Units.Prefix (Sources, Units.Package_Body);" ++
    expectedTokens "Start : constant Cursor := Sources.Units (Units.Package_Body).First;" ++
    expectedTokens "Clauses : constant Names.Context_Result := Names.Read_Context (Impl, Start);" ++
    expectedTokens "First : constant Literal_Position := Skip_At (Impl," ++
    expectedTokens "Package_Word (Impl, Package_Word (Impl, Clauses.After, \"package\"), \"body\"));" ++
    expectedTokens "Last : constant Literal_Position := Name_After (Impl, First); begin" ++
    reject (expectedTokens "not Valid_State (Impl, Frame) or else Clauses.After /= Start" ++
      expectedTokens "or else not Packages.Same_Name (Impl, (First, Last), (Info.Name_First, Info.Name_After))") ++
    expectedTokens "Info.IO_Loaded := Clauses.IO_With or Clauses.Arguments_With;" ++
    expectedTokens "Info.Body_Name_First := First; Info.Body_Name_After := Last; Frame.Context_First := Start;" ++
    expectedTokens "Frame.Position := Spark_Pragma_After (Impl, Take_Token (Impl, Last, Is_Keyword));" ++
    frameGuard "impl" ++ expectedTokens "Protected_Body_At (Impl, Frame, Info);" ++ requireFrame ++
    expectedTokens "Workers := Silver_Static_Tasks.Completions (Impl, Frame.Position, Info, Declared);"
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

/-- Both functions are selected uniquely from the full compiler unit. The
order and defaults of the result record identify the success pair and the
failure return, including the empty topology. -/
structure Checked (spec body : List String) : Prop where
  entries : EntryNative.Checked body
  record : Silver.Lexical.SourceBridge.recordDeclaration "task_inventory" spec = some resultType
  empty : Silver.Source.declaration "no_tasks" spec = some (expectedTokens "constant Task_Inventory := (others => <>)")
  publicHeader : functionHeader "inspect_tasks" ";" spec = some contract
  entryHeader : functionHeader "task_main" "is" body = some mainHeader
  entryBody : ordinaryFunction "task_main" body = some mainBody.render
  inspectHeader : functionHeader "inspect_tasks" "is" body = some signature
  inspectBody : ordinaryFunction "inspect_tasks" body = some program.render

theorem actual : Checked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens where
  entries := EntryNative.actual
  record := by decide +kernel
  empty := by decide +kernel
  publicHeader := by decide +kernel
  entryHeader := by decide +kernel
  entryBody := by decide +kernel
  inspectHeader := by decide +kernel
  inspectBody := by decide +kernel

end Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
