module

public import Silver.ScalarCallFunctionHeadNative
public import Silver.ScalarCallWrittenAssociation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.FunctionHeadNative
open PackageBindings Predicate SourceBridge

def validHead (catalog : Visibility.Catalog) : Head → Bool
  | none => false
  | some (.localFunction i, _) => decide ((catalog.role = .main ∨ catalog.role = .closedLocal) ∧
      i ≤ catalog.locals.items.length)
  | some (.packageFunction i, _) => decide ((catalog.role = .main ∨ catalog.role = .packageRoutine) ∧
      i ≤ catalog.library.completed ∧ (catalog.library.routineAt i).kind = .function)

theorem resolve_post {text : Text} {ctx catalog mask position callee after} (bounded : position ≤ text.bytes.length + 1)
    (found : resolver.eval text ctx catalog position mask = some (callee, after)) :
    position < after ∧ after ≤ text.bytes.length + 1 ∧ validHead catalog (some (callee, after)) = true := by
  obtain ⟨ref, pre, original, visible, selected, rfl⟩ := (resolve_iff bounded).mp found
  have parsed := QualifiedNames.read_complete original
  have span := QualifiedNames.read_success text.bytes position bounded (parsed ▸ visible.1)
  rw [parsed] at span
  refine ⟨span.2.2.1, span.2.2.2, ?_⟩
  cases pre <;> cases callee <;> simp only [Visibility.Selected] at selected
  · obtain ⟨_, route⟩ := visible
    cases role : catalog.role <;> simp_all [validHead, selected.active]
  · obtain ⟨_, route⟩ := visible
    cases role : catalog.role <;> simp_all [validHead, selected.1.active]

/-- Each arm of Input_Association supplies its physical formal table. Both
function and procedure package calls use the same reverse specification-name scan. -/
inductive AssociationTable | localFunctions | packageFormals

def packageAssociation (text : Text) (info : Metadata) (position first last ordinal : Nat) (named : Bool) :
    ActualAssociation :=
  let start := Compose.skipAt text.bytes position
  let after := Compose.nameAfter text.bytes start
  let payload := Compose.fixedAfter text.bytes after "=>" false
  if position = 0 then invalidAssociation
  else if payload = 0 then (if named then invalidAssociation else ⟨ordinal, position, false⟩)
  else
    let slot := lastSlot (packageLabel text info ⟨start, after⟩) first (last + 1 - first)
    if slot = 0 then invalidAssociation else ⟨slot, payload, true⟩

def AssociationTable.eval (text : Text) (catalog : Visibility.Catalog) (position first last ordinal : Nat)
    (named : Bool) : AssociationTable → ActualAssociation
  | .localFunctions => functionAssociation text.bytes position catalog.locals first last ordinal named
  | .packageFormals => packageAssociation text catalog.library position first last ordinal named

def AssociationTable.render : AssociationTable → List String
  | .localFunctions => expectedTokens "Function_Association (Text, Position, Catalog.Locals, First, Last, Ordinal, Named)"
  | .packageFormals => expectedTokens "Package_Association (Text, Position, Catalog.Library_Info, First, Last, Ordinal, Named)"

def associationTokens : List String := expectedTokens "if Head.Origin = Local_Function then" ++
  AssociationTable.localFunctions.render ++ ["else"] ++ AssociationTable.packageFormals.render

theorem association_equation (text : Text) (catalog : Visibility.Catalog) (callee : Callee) (position first last ordinal : Nat)
    (named : Bool) : (match callee with
      | .localFunction _ => AssociationTable.localFunctions
      | .packageFunction _ => .packageFormals).eval text catalog position first last ordinal named =
    inputAssociation text catalog callee position first last ordinal named := by
  cases callee <;> rfl

/-- A successful named package association selects the last matching slot in
the independently supplied formal slice. This holds even when names repeat. -/
theorem named_package_slot {text : Text} {info : Metadata} {position first last ordinal : Nat} {named : Bool}
    {slot payload : Nat} (within : first ≤ last) (positive : 0 < slot)
    (selected : packageAssociation text info position first last ordinal named = ⟨slot, payload, true⟩) :
    let start := Compose.skipAt text.bytes position
    let stop := Compose.nameAfter text.bytes start
    first ≤ slot ∧ slot ≤ last ∧ packageLabel text info ⟨start, stop⟩ slot = true ∧
      ∀ other, slot < other → other ≤ last → packageLabel text info ⟨start, stop⟩ other = false := by
  dsimp only
  let start := Compose.skipAt text.bytes position
  let stop := Compose.nameAfter text.bytes start
  let arrow := Compose.fixedAfter text.bytes stop "=>" false
  let test := packageLabel text info ⟨start, stop⟩
  let index := lastSlot test first (last + 1 - first)
  change (if position = 0 then invalidAssociation else if arrow = 0 then
    (if named then invalidAssociation else ⟨ordinal, position, false⟩)
    else if index = 0 then invalidAssociation else ⟨index, arrow, true⟩) = _ at selected
  by_cases missing : position = 0
  · simp [missing, invalidAssociation] at selected
  by_cases positional : arrow = 0
  · cases named <;> simp [missing, positional, invalidAssociation] at selected
  by_cases absent : index = 0
  · simp [missing, positional, absent, invalidAssociation] at selected
  simp only [ite_eq_right missing, ite_eq_right positional, ite_eq_right absent] at selected
  have indexEq : lastSlot test first (last + 1 - first) = slot := congrArg ActualAssociation.formal selected
  obtain ⟨lower, upper, matched, later⟩ := (lastSlot_iff positive).mp indexEq
  exact ⟨lower, by omega, matched, fun other above bound => later other above (by omega)⟩

def packageAssociationHeader := expectedTokens "(Text : String; Position : Literal_Position; Info : Packages.Metadata; First, Last, Ordinal : Packages.Formal_Index; Named : Boolean) return Actual_Association"
def inputAssociationHeader := expectedTokens "(Text : String; Position : Literal_Position; Catalog : Function_Catalog; Head : Function_Head; First, Last, Ordinal : Functions.Formal_Index; Named : Boolean) return Actual_Association"
def associationPre := expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1"
def packageAssociationTokens := expectedTokens "Start : constant Literal_Position := Skip_At (Text, Position); After : constant Literal_Position := Name_After (Text, Start); Payload : constant Literal_Position := Take_Token (Text, After, Arrow); begin" ++
  expectedTokens "if Position = 0 then return Invalid_Association; elsif Payload = 0 then return (if Named then Invalid_Association else (Ordinal, Position, False)); end if;" ++
  expectedTokens "for Slot in reverse First .. Last loop if Packages.Same_Name (Text, Info.Parameters (Slot).Spec_Name, (Start, After)) then return (Slot, Payload, True); end if; end loop; return Invalid_Association; end Package_Association;"
def headArgs := expectedTokens "(Catalog : Function_Catalog; Head : Function_Head)"
def validPre := expectedTokens "with Global => null, Pre => Valid_Function_Head (Catalog, Head)"

structure FormalsChecked (tokens : List String) : Prop where
  validHeader : functionHeader "valid_function_head" "is" tokens = some (headArgs ++ expectedTokens "return Boolean")
  validBody : expressionDeclaration "valid_function_head" tokens = some (expectedTokens
    "case Head.Origin is when Local_Function => Catalog.Role in Main_Unit | Closed_Local and then Head.Local_Id <= Catalog.Locals.Count, when Library_Function => Catalog.Role in Main_Unit | Package_Routine and then Head.Library_Id <= Catalog.Library_Info.Completed and then Catalog.Library_Info.Routines (Head.Library_Id).Kind = Packages.Function_Routine, when No_Function => False", [])
  signatureHeader : functionHeader "function_signature" "is" tokens = some (headArgs ++ expectedTokens "return Functions.Signature")
  signatureBody : expressionDeclaration "function_signature" tokens = some (expectedTokens
    "case Head.Origin is when No_Function => Functions.Empty_Signature, when Local_Function => Catalog.Locals.Items (Head.Local_Id), when Library_Function => (declare Item : constant Packages.Routine := Catalog.Library_Info.Routines (Head.Library_Id); begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Formal_First, Item.Count, Item.Result_Kind, Item.Result_Bounds))", validPre)
  limitHeader : functionHeader "input_limit" "is" tokens = some (headArgs ++ expectedTokens "return Functions.Formal_Count")
  limitBody : expressionDeclaration "input_limit" tokens = some (expectedTokens
    "if Head.Origin = Local_Function then Catalog.Locals.Parameter_Count else Catalog.Library_Info.Parameter_Count", validPre)
  formalHeader : functionHeader "function_input" "is" tokens = some (expectedTokens
    "(Catalog : Function_Catalog; Head : Function_Head; Slot : Functions.Formal_Index) return Functions.Formal")
  formalBody : expressionDeclaration "function_input" tokens = some (expectedTokens
    "if Head.Origin = Local_Function then Catalog.Locals.Parameters (Slot) else (declare Item : constant Packages.Formal := Catalog.Library_Info.Parameters (Slot); begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Kind, Item.Bounds, 0))",
    validPre ++ expectedTokens "and then Slot <= Input_Limit (Catalog, Head)")
  modesHeader : functionHeader "library_inputs_valid" "is" tokens = some (expectedTokens
    "(Catalog : Function_Catalog; First, Last : Functions.Formal_Index) return Boolean")
  modesBody : expressionDeclaration "library_inputs_valid" tokens = some (expectedTokens
    "for all Index in First .. Last => Catalog.Library_Info.Parameters (Index).Mode = Procedures.Input",
    expectedTokens "with Global => null, Pre => First <= Last and then Last <= Catalog.Library_Info.Parameter_Count")
  packageSpec : functionHeader "package_association" ";" tokens = some (packageAssociationHeader ++ associationPre ++ expectedTokens
    "and then First <= Ordinal and then Ordinal <= Last and then Last <= Info.Parameter_Count, Post => Package_Association'Result.Payload_First <= Text'Last + 1 and then (Package_Association'Result.Formal = 0 or else (Package_Association'Result.Formal in First .. Last and then Package_Association'Result.Payload_First >= Position))")
  packageHeader : functionHeader "package_association" "is" tokens = some packageAssociationHeader
  packageBody : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "package_association" tokens = some packageAssociationTokens
  associationSpec : functionHeader "input_association" ";" tokens = some (inputAssociationHeader ++ associationPre ++ expectedTokens
    "and then Valid_Function_Catalog (Text, Catalog) and then Valid_Function_Head (Catalog, Head) and then First <= Ordinal and then Ordinal <= Last and then Last <= Input_Limit (Catalog, Head), Post => Input_Association'Result.Payload_First <= Text'Last + 1 and then (Input_Association'Result.Formal = 0 or else (Input_Association'Result.Formal in First .. Last and then Input_Association'Result.Payload_First >= Position))")
  associationHeader : functionHeader "input_association" "is" tokens = some inputAssociationHeader
  associationBody : expressionDeclaration "input_association" tokens = some (associationTokens, [])

end Silver.ScalarFunctions.Occurrence.Mixed.FunctionHeadNative
