module

public import Silver.ScalarCallProcedureBodyNative
public import Silver.ScalarExpressionFunctionPackage

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.RoutineCatalogNative
open Compose Predicate SourceBridge ExpressionFunctions PackageBindings

inductive SourceTable | procedure | function

def SourceTable.first (frame : ParserState) : SourceTable → Nat
  | .procedure => frame.firstProcedureParameter
  | .function => frame.firstParameter

def SourceTable.last (frame : ParserState) : SourceTable → Nat
  | .procedure => frame.procedures.parameters.length
  | .function => frame.functions.parameters.length

def SourceTable.name (frame : ParserState) (slot : Nat) : SourceTable → NameSpan
  | .procedure =>
      let p := ProcedureBindings.parameter frame.procedures slot
      ⟨p.first, p.after⟩
  | .function =>
      let p := FunctionBindings.parameter frame.functions slot
      ⟨p.first, p.after⟩

def indices (first count : Nat) : List Nat := (List.range' 1 count).map fun i => first + i - 1

theorem indices_eq (first count : Nat) : indices first count = List.range' first count := by
  simp only [indices, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i _
  change first + (1 + i) - 1 = first + i
  omega

def localCatalogAt (frame : ParserState) (procedure : Bool) : Visibility.Catalog :=
  let source : SourceTable := if procedure then .procedure else .function
  let first := source.first frame
  let last := source.last frame
  let count := if 0 < first ∧ first ≤ last then last - first + 1 else 0
  {role := .closedLocal
   locals := frame.functions
   library := {}
   subtypes := frame.subtypeNames
   formals := (indices first count).map (fun slot => source.name frame slot)
   allowsProtectedCalls := false}

theorem local_function (frame : ParserState) : localCatalogAt frame false = ExpressionFunctions.localCatalog frame := by
  simp only [localCatalogAt, Bool.false_eq_true, ↓reduceIte, SourceTable.first, SourceTable.last, indices_eq]
  rfl

theorem local_procedure (frame : ParserState) : localCatalogAt frame true = ProcedureBodyNative.closedCatalog frame := by
  simp only [localCatalogAt, ↓reduceIte, SourceTable.first, SourceTable.last, indices_eq]
  rfl

def packageCatalogAt (frame : ParserState) (info : Metadata) (item : Routine) (inAction : Bool) : Visibility.Catalog :=
  ⟨if inAction then .protectedAction else .packageRoutine, {}, info, frame.subtypeNames,
    (indices item.formalFirst item.count).map (fun slot => (info.parameterAt slot).bodyName),
    !inAction && decide (item.kind = .procedure)⟩

theorem package_header (h : PackageHeader) : packageCatalogAt h.frame h.signature.info h.item h.inAction = h.catalog := by
  simp only [packageCatalogAt, PackageHeader.catalog, ApplicationPackageBodies.formalIndices, indices_eq, List.range'_eq_map_range]

def SourceTable.firstTokens : SourceTable → List String
  | .procedure => expectedTokens "Frame.First_Procedure_Parameter"
  | .function => expectedTokens "Frame.First_Parameter"

def SourceTable.lastTokens : SourceTable → List String
  | .procedure => expectedTokens "Frame.Procedures.Parameter_Count"
  | .function => expectedTokens "Frame.Functions.Parameter_Count"

def SourceTable.nameTokens : SourceTable → List String
  | .procedure => expectedTokens "(Frame.Procedures.Parameters (First + I - 1).First, Frame.Procedures.Parameters (First + I - 1).After)"
  | .function => expectedTokens "(Frame.Functions.Parameters (First + I - 1).First, Frame.Functions.Parameters (First + I - 1).After)"

def selection (source : SourceTable → List String) : List String :=
  expectedTokens "(if Procedure_Body then" ++ source .procedure ++ expectedTokens "else" ++ source .function ++ [")"]

def localTokens : List String :=
  expectedTokens "declare First : constant Functions.Formal_Count :=" ++ selection SourceTable.firstTokens ++
  expectedTokens "; Last : constant Functions.Formal_Count :=" ++ selection SourceTable.lastTokens ++
  expectedTokens "; Count : constant Functions.Formal_Count := (if First in 1 .. Last then Last - First + 1 else 0); begin" ++
  expectedTokens "(Formal_Count => Count, Role => Closed_Local, Allows_Protected_Calls => False, Locals => Frame.Functions, Library_Info => Packages.Empty_Metadata, Type_Names => Frame.Subtype_Names, Formals => (for I in 1 .. Count =>" ++
  selection SourceTable.nameTokens ++ [")", ")"]

def packageTokens : List String := expectedTokens
  "(Formal_Count => Item.Count, Role => (if Protected_Body then Protected_Action else Package_Routine), Allows_Protected_Calls => not Protected_Body and then Item.Kind = Packages.Procedure_Routine, Locals => Functions.Empty_Metadata, Library_Info => Info, Type_Names => Frame.Subtype_Names, Formals => (for I in 1 .. Item.Count => Info.Parameters (Item.Formal_First + I - 1).Body_Name))"

structure Checked (tokens : List String) : Prop where
  localHeader : functionHeader "local_catalog" "is" tokens =
    some (expectedTokens "(Frame : Parser_State; Procedure_Body : Boolean) return Function_Catalog")
  localBody : expressionDeclaration "local_catalog" tokens = some (localTokens, expectedTokens "with Global => null")
  packageHeader : functionHeader "package_catalog" "is" tokens = some
    (expectedTokens "(Frame : Parser_State; Info : Packages.Metadata; Item : Packages.Routine; Protected_Body : Boolean) return Function_Catalog")
  packageBody : expressionDeclaration "package_catalog" tokens = some (packageTokens, expectedTokens
    "with Global => null, Pre => Item.Count = 0 or else (Item.Formal_First in 1 .. Info.Parameter_Count and then Item.Count <= Info.Parameter_Count - Item.Formal_First + 1)")

end Silver.ScalarFunctions.Occurrence.Mixed.RoutineCatalogNative
