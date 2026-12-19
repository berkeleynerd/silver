module

public import Silver.ScalarWorkerInspectRender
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

/-- The inspector and all its scalar helpers are selected uniquely from the full compiler unit. The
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
  inspectBody : ordinaryFunction "inspect_tasks" body = some ScalarWorkers.InspectNative.selection.render
  scalar : ScalarWorkers.InspectNative.Checked body

theorem actual : Checked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens where
  entries := EntryNative.actual
  record := by decide +kernel
  empty := by decide +kernel
  publicHeader := by decide +kernel
  entryHeader := by decide +kernel
  entryBody := by decide +kernel
  inspectHeader := by decide +kernel
  inspectBody := by decide +kernel
  scalar := {
    signatureHeader := by decide +kernel
    signatureBody := by decide +kernel
    actionHeader := by decide +kernel
    actionBody := by decide +kernel
    scalarHeader := by decide +kernel
    scalarBody := by decide +kernel
  }

end Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
