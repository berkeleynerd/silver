module

public import Silver.ScalarCallConditionNativeRelationModel
public import Silver.ScalarOutputGroupMark

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Classifier
open Compose Predicate PackageBindings SourceBridge

def spelling : Operand → String
  | .boolean => "boolean_operand"
  | .integer => "integer_operand"
  | .string => "string_operand"
  | .character => "character_operand"

/-- Each exit carries the result actually returned at that branch of the
classifier. The two group scans inspect different marks in the same source. -/
inductive Exit
  | marked | outside | number | quoted | apostrophe | prefixNot | missing | scalar
  | integerCall | booleanCall | qualified | absolute | booleanArray | integerArray
  | nominal | character | indexed | string | flag | image | fallback

abbrev Branches := Exit → Operand

def branches : Branches
  | .marked | .outside | .prefixNot | .missing | .booleanCall | .qualified | .booleanArray | .flag | .fallback => .boolean
  | .number | .scalar | .integerCall | .absolute | .integerArray | .nominal => .integer
  | .quoted | .string | .image => .string
  | .apostrophe | .character | .indexed => .character

def returned (b : Branches) (site : Exit) : List String := ["return", spelling (b site), ";"]

def body (b : Branches) : List String :=
  expectedTokens "Open_After : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis); First : Literal_Position := Skip_At (Text, Position); Reference : Scalar_Expressions.Name_Reference; Target : Binding_Count; Array_Id : Array_Bindings.Binding_Count; Start : Literal_Position; begin" ++
  expectedTokens "if Open_After /= 0 then if Group_Contains (Text, Open_After, Boolean_Operator) then" ++ returned b .marked ++
  expectedTokens "end if; First := Skip_At (Text, Scalar_Expressions.Read_Openings (Text, Open_After).Position); end if;" ++
  expectedTokens "if First = 0 or else First > Text'Last then" ++ returned b .outside ++
  expectedTokens "elsif Text (First) in '0' .. '9' | '+' | '-' then" ++ returned b .number ++
  expectedTokens "elsif Text (First) = Character'Val (34) then" ++ returned b .quoted ++
  expectedTokens "elsif Text (First) = Character'Val (39) then" ++ returned b .apostrophe ++
  expectedTokens "end if; if Take_Token (Text, First, Not_Keyword) /= 0 then" ++ returned b .prefixNot ++
  expectedTokens "end if; Reference := Scalar_Expressions.Read_Reference (Text, First); if Reference.After = 0 then" ++ returned b .missing ++
  expectedTokens "end if; if Scalar_Expressions.Lookup (Text, Context.Scalar_Names, Reference.First, Reference.After, Reference.Qualifier_First, Reference.Qualifier_After) /= 0 then" ++ returned b .scalar ++
  expectedTokens "end if; if Catalog.Role /= No_User_Calls then declare Head : constant Function_Head := Resolve_Function (Text, Context, Catalog, First, Policy.Mask); begin if Head.Origin /= No_Function then return (if Function_Signature (Catalog, Head).Result_Kind = Functions.Integer_Kind then" ++
  [spelling (b .integerCall), "else", spelling (b .booleanCall)] ++ expectedTokens "); end if; end; end if;" ++
  expectedTokens "if Reference.Qualifier_First /= 0 then" ++ returned b .qualified ++
  expectedTokens "elsif Name_Is (Text, Reference.First, Reference.After, \"abs\") then" ++ returned b .absolute ++
  expectedTokens "end if; Array_Id := Array_Bindings.Lookup (Text, Context.Array_Names, Reference.First, Reference.After); if Array_Id /= 0 then if Context.Array_Names.Items (Array_Id).Boolean_Elements then" ++
  returned b .booleanArray ++ ["else"] ++ returned b .integerArray ++
  expectedTokens "end if; elsif Array_Bindings.Lookup_Type (Text, Context.Array_Names.Types, Reference.First, Reference.After) /= 0 then" ++ returned b .nominal ++
  expectedTokens "end if; Target := Lookup_Name (Text, Context.Names, Reference.First, Reference.After); if Target /= 0 then if Context.Names.Items (Target).Is_Character then" ++ returned b .character ++
  expectedTokens "end if; Start := Take_Token (Text, Reference.After, Left_Parenthesis); if Start /= 0 and then not Group_Contains (Text, Start, Index_Range) then" ++
  returned b .indexed ++ ["else"] ++ returned b .string ++
  expectedTokens "end if; elsif Boolean_Atom_After (Text, Context, First) /= 0 then" ++ returned b .flag ++
  expectedTokens "elsif Name_Is (Text, Reference.First, Reference.After, Integer_Type_Word) and then Take_Token (Text, Reference.After, Apostrophe) /= 0 then" ++
  returned b .image ++ ["else"] ++ returned b .fallback ++ expectedTokens "end if; end Relation_Operand_At;"

def header := expectedTokens
  "(Text : String; Context : Body_Context; Position : Literal_Position; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Relation_Operand"

def specification := header ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)"

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "relation_operand_at" ";" tokens = some specification
  implementation : functionHeader "relation_operand_at" "is" tokens = some header
  commands : BooleanDeclarationNative.SourceChecks.ordinaryFunction "relation_operand_at" tokens = some (body branches)

def object (b : Branches) (text : Source) (ctx : ParseContext) (first : Nat) (ref : QualifiedNames.Reference) : Operand :=
  if ref.qualifierFirst ≠ 0 then b .qualified
  else if Named.nameIs text ref.first ref.after ("abs".toList.map Char.toNat) then b .absolute
  else
    let array := ArrayBindings.lookup text ctx.arrayNames ref.first ref.after
    if array ≠ 0 then if (ArrayBindings.binding ctx.arrayNames array).isBoolean then b .booleanArray else b .integerArray
    else if ArrayBindings.lookupType text ctx.arrayTypes ref.first ref.after ≠ 0 then b .nominal
    else
      let target := Compose.lookupName text ctx.names ref.first ref.after
      if target ≠ 0 then
        if ((ctx.names.get target).getD {}).isCharacter then b .character
        else
          let start := ScalarExpression.symbol text ref.after 40
          if start ≠ 0 ∧ GroupScan.contains text start .indexRange = false then b .indexed else b .string
      else if booleanAtomAfter text ctx first ≠ 0 then b .flag
      else if Named.nameIs text ref.first ref.after ("integer".toList.map Char.toNat) ∧
          ScalarExpression.symbol text ref.after 39 ≠ 0 then b .image
      else b .fallback

def name (b : Branches) (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (first : Nat) : Operand :=
  let ref := QualifiedNames.read file.prefixBytes first
  if ref.after = 0 then b .missing
  else if ScalarExpression.lookup file.prefixBytes ctx.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter ≠ 0
    then b .scalar
  else if catalog.role ≠ .noUserCalls then
    match Visibility.readHead file.text ctx catalog mask first with
    | some (callee, _) => if (sourceSignature catalog callee).resultKind = .integer then b .integerCall else b .booleanCall
    | none => object b file.prefixBytes ctx first ref
  else object b file.prefixBytes ctx first ref

def atFirst (b : Branches) (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (first : Nat) : Operand :=
  let ch := Cursor.byteAt file.prefixBytes first
  if first = 0 ∨ first > file.prefixBytes.length then b .outside
  else if (48 ≤ ch ∧ ch ≤ 57) ∨ ch = 43 ∨ ch = 45 then b .number
  else if ch = 34 then b .quoted
  else if ch = 39 then b .apostrophe
  else if fixedAfter file.prefixBytes first "not" true ≠ 0 then b .prefixNot
  else name b file ctx catalog mask first

def eval (b : Branches) (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (p : Nat) : Operand :=
  let opened := ScalarExpression.symbol file.prefixBytes p 40
  if opened ≠ 0 then
    if GroupScan.contains file.prefixBytes opened .booleanOperator then b .marked
    else if bound : opened ≤ file.prefixBytes.length + 1 then
      atFirst b file ctx catalog mask (skipAt file.prefixBytes (ScalarExpression.Precedence.openings file.prefixBytes opened 0 bound).position)
    else b .outside
  else atFirst b file ctx catalog mask (skipAt file.prefixBytes p)

private theorem object_kind (text : Source) (ctx : ParseContext) (first : Nat) (ref : QualifiedNames.Reference) :
    (object branches text ctx first ref).kind = objectKind text ctx first ref := by
  simp only [object, objectKind]
  repeat' split
  all_goals first | rfl | contradiction

private theorem name_kind (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan) (first : Nat) :
    (name branches file ctx catalog mask first).kind = nameKind file ctx catalog mask first := by
  simp only [name, nameKind]
  split <;> rename_i valid
  · rfl
  split <;> rename_i scalar
  · rfl
  by_cases none : catalog.role = .noUserCalls
  · simp only [none, ne_eq, not_true_eq_false, ↓reduceIte, object_kind]
  · rw [ite_eq_left none, ite_eq_right none]
    cases selected : Visibility.readHead file.text ctx catalog mask first with
    | none => exact object_kind ..
    | some head => cases h : (sourceSignature catalog head.1).resultKind <;> simp [functionKind, h, branches, Operand.kind]

private theorem first_kind (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan) (first : Nat) :
    (atFirst branches file ctx catalog mask first).kind =
      (let ch := Cursor.byteAt file.prefixBytes first
       if first = 0 ∨ first > file.prefixBytes.length then .boolean
       else if (48 ≤ ch ∧ ch ≤ 57) ∨ ch = 43 ∨ ch = 45 then .integer
       else if ch = 34 then .string else if ch = 39 then .character
       else if fixedAfter file.prefixBytes first "not" true ≠ 0 then .boolean else nameKind file ctx catalog mask first) := by
  simp only [atFirst]
  repeat' split
  all_goals first | rfl | exact name_kind .. | contradiction

/-- A matched group operator returns Boolean immediately. Otherwise the
written literal, visible function or original object gives the grammar its
type. The cursor bound discharges the domain of Read_Openings. -/
theorem meaning (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    {p : Nat} (bound : p ≤ file.prefixBytes.length + 1) :
    (eval branches file ctx catalog mask p).kind = operandKind file ctx catalog mask p := by
  unfold eval operandKind classificationStart
  by_cases opened : ScalarExpression.symbol file.prefixBytes p 40 ≠ 0
  · have limit := (ScalarExpression.symbol_bounds bound opened).2
    simp only [ite_eq_left opened, ite_eq_right opened, dite_eq_left limit]
    split
    · rfl
    · exact first_kind ..
  · have zero := Classical.not_not.mp opened
    simp only [zero, ne_eq, not_true_eq_false, ↓reduceIte]
    exact first_kind ..

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Classifier
