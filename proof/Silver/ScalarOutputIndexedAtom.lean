module

public import Silver.ScalarOutputImageAtom
public import Silver.ScalarOutputGroupMark

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.IndexedAtom
open Compose Initializers Predicate PackageBindings ScalarReadEffects ScalarExpression.Native SourceBridge

structure Head where
  first : Nat
  after : Nat
  target : Nat
  info : BindingInfo
  start : Nat

def headAt (text : Source) (ctx : ParseContext) (p : Nat) : Head :=
  let first := skipAt text p
  let after := nameAfter text first
  let target := lookupName text ctx.names first after
  ⟨first, after, target, (ctx.names.get target).getD {}, fixedAfter text after "(" false⟩

inductive Test | absent | character | dynamic | scalar | noProgress | wrongMark

def Test.render : Test → List String
  | .absent => expectedTokens "Target = 0"
  | .character => expectedTokens "Names.Items (Target).Is_Character"
  | .dynamic => expectedTokens "Names.Items (Target).Dynamic"
  | .scalar => expectedTokens "Scalar_Expressions.Lookup (Text, Scalar_Names, First, After) /= 0"
  | .noProgress => expectedTokens "Start <= Position"
  | .wrongMark => expectedTokens "Group_Contains (Text, Start, Index_Range) = Character_Element"

def Test.eval (text : Source) (ctx : ParseContext) (p : Nat) (h : Head) (element : Bool) : Test → Bool
  | .absent => decide (h.target = 0)
  | .character => h.info.isCharacter
  | .dynamic => h.info.dynamic
  | .scalar => decide (ScalarExpression.lookup text ctx.scalarNames h.first h.after ≠ 0)
  | .noProgress => decide (h.start ≤ p)
  | .wrongMark => decide (GroupScan.contains text h.start .indexRange = element)

def tests : List Test := [.absent, .character, .dynamic, .scalar, .noProgress, .wrongMark]

def elementResult (target following : Nat) (lo : FullResult) : Atom :=
  ⟨⟨following, 0, 1, 1, false, true, false, target, lo.operands + 1, .singleton 1, .singleton 1⟩, lo.reads⟩

def sliceResult (target following : Nat) (lo hi : FullResult) : Atom :=
  ⟨⟨following, 0, StringIndexing.sliceMinimum lo.bounds hi.bounds, StringIndexing.sliceMaximum lo.bounds hi.bounds,
    false, true, false, target, (lo.operands + hi.operands) + 1, lo.bounds, hi.bounds⟩, unionReads lo.reads hi.reads⟩

def rejectsElement (position following : Nat) (info : BindingInfo) (lo : FullResult) : Bool :=
  decide (following ≤ position ∨ lo.operands = maxExpressionOperands ∨
    lo.bounds.lower < info.firstIndex ∨ info.lastIndex < lo.bounds.upper)

def rejectsSlice (text : Source) (ctx : ParseContext) (position following : Nat) (info : BindingInfo)
    (lo hi : FullResult) : Bool :=
  decide (following ≤ position ∨ hi.bounds.isEmpty = true ∨ lo.operands + hi.operands ≥ maxExpressionOperands ∨
    lo.bounds.upper - hi.bounds.lower > Integer.maxValue ∨
    ((!lo.isStatic || !hi.isStatic) && guardedAt text ctx.contextFirst position 0 false false) = true ∨
    (lo.bounds.lower ≤ hi.bounds.upper ∧ (lo.bounds.lower < info.firstIndex ∨ info.lastIndex < hi.bounds.upper)))

def read (text : Source) (ctx : ParseContext) (p : Nat) (element : Bool) (integer : Nat → FullResult) : Atom :=
  let h := headAt text ctx p
  if tests.any (Test.eval text ctx p h element) then ImageAtom.invalidAtom else
    let lo := integer h.start
    if lo.after = 0 ∨ lo.bounds.isEmpty = true then ImageAtom.invalidAtom else
    if element then
      let following := fixedAfter text lo.after ")" false
      if rejectsElement p following h.info lo then ImageAtom.invalidAtom else elementResult h.target following lo
    else
      let mark := fixedAfter text lo.after ".." false
      if mark = 0 then ImageAtom.invalidAtom else
      let hi := integer mark
      let following := fixedAfter text hi.after ")" false
      if rejectsSlice text ctx p following h.info lo hi then ImageAtom.invalidAtom else
      if StringIndexing.sliceMaximum lo.bounds hi.bounds > maxSourceLength then ImageAtom.invalidAtom
      else sliceResult h.target following lo hi

/-- This dispatch recovers the original binding row and compares the group
mark with the requested result kind before either Integer reader is called. -/
theorem head_selected {text ctx p after target info start element}
    (source : TextNameAt text ctx p after target info) (fixed : info.dynamic = false) (str : info.isCharacter = false)
    (opening : ScalarExpression.SymbolAt text after 40 start) (advanced : p < start)
    (mark : GroupScan.contains text start .indexRange ≠ element) :
    let h := headAt text ctx p
    h.target = target ∧ h.info = info ∧ h.start = start ∧ tests.any (Test.eval text ctx p h element) = false := by
  obtain ⟨_, name⟩ := source.spelling
  have first := (lookupName_found (source.selected ▸ source.positive)).1
  have endName : nameAfter text (skipAt text p) = after := by simp [nameAfter, first, Named.identifierEnd_complete name]
  have openToken : fixedAfter text after "(" false = start := ImageAtom.fixed_of_symbol (by decide) (by decide) opening
  simp [headAt, tests, Test.eval, endName, source.selected, source.typed, openToken, source.positive, fixed, str,
    source.unmasked, Nat.not_le.mpr advanced, mark]

theorem element_at {text ctx p nameStop target info start after} (integer : Nat → FullResult)
    (source : TextNameAt text ctx p nameStop target info) (fixed : info.dynamic = false) (str : info.isCharacter = false)
    (opening : ScalarExpression.SymbolAt text nameStop 40 start) (advanced : p < start)
    (mark : GroupScan.contains text start .indexRange = false) (present : (integer start).after ≠ 0)
    (domain : (integer start).bounds.isEmpty = false) (close : ScalarExpression.SymbolAt text (integer start).after 41 after)
    (accept : rejectsElement p after info (integer start) = false) :
    read text ctx p true integer = elementResult target after (integer start) := by
  obtain ⟨id, row, first, ok⟩ := head_selected source fixed str opening advanced (element := true) (by simp [mark])
  have finish : fixedAfter text (integer start).after ")" false = after := ImageAtom.fixed_of_symbol (by decide) (by decide) close
  simp [read, id, row, first, ok, present, domain, finish, accept]

theorem slice_at {text ctx p nameStop target info start separator after} (integer : Nat → FullResult)
    (source : TextNameAt text ctx p nameStop target info) (fixed : info.dynamic = false) (str : info.isCharacter = false)
    (opening : ScalarExpression.SymbolAt text nameStop 40 start) (advanced : p < start)
    (mark : GroupScan.contains text start .indexRange = true) (present : (integer start).after ≠ 0)
    (domain : (integer start).bounds.isEmpty = false) (range : PunctuationAt text (integer start).after ".." separator)
    (close : ScalarExpression.SymbolAt text (integer separator).after 41 after)
    (accept : rejectsSlice text ctx p after info (integer start) (integer separator) = false)
    (fits : StringIndexing.sliceMaximum (integer start).bounds (integer separator).bounds ≤ maxSourceLength) :
    read text ctx p false integer = sliceResult target after (integer start) (integer separator) := by
  obtain ⟨id, row, first, ok⟩ := head_selected source fixed str opening advanced (element := false) (by simp [mark])
  obtain ⟨mid, nz⟩ := (punctuation_iff (by decide)).mp range
  have finish : fixedAfter text (integer separator).after ")" false = after := ImageAtom.fixed_of_symbol (by decide) (by decide) close
  simp [read, id, row, first, ok, present, domain, mid, nz, finish, accept, Nat.not_lt.mpr fits]

noncomputable def reached (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (p : Nat) (element : Bool) : Atom :=
  read file.prefixBytes ctx p element (NativeInput.callsAt file ctx catalog policy facts model bodies lengths).integer

def bodyTokens : List String :=
  (expectedTokens "First : constant Literal_Position := Skip_At (Text, Position); After : constant Literal_Position := Name_After (Text, First); Target : constant Binding_Count :=" ++
    expectedTokens "Lookup_Name (Text, Names, First, After); Start : constant Literal_Position := Take_Token (Text, After, Left_Parenthesis); Low, High :" ++
    expectedTokens "Scalar_Expressions.Expression_Result; Following : Literal_Position; Minimum, Maximum : Scalars.Wide; begin if") ++
  List.intercalate ["or", "else"] (tests.map Test.render) ++ expectedTokens "then return Invalid_Value; end if; Low :=" ++
  ImageAtom.integerCall "start" ++ (expectedTokens "; if Low.After = 0 or else Scalars.Is_Empty (Low.Bounds) then return Invalid_Value; end if; if Character_Element then Following := Take_Token (Text, Low.After," ++
    expectedTokens "Right_Parenthesis); if Following <= Position or else Low.Operands = Max_Expression_Operands or else Low.Bounds.Lower < Names.Items (Target).First_Index or else" ++
    expectedTokens "Low.Bounds.Upper > Names.Items (Target).Last_Index then return Invalid_Value; end if; return (After => Following, Value_First => 0, Minimum_Length => 1," ++
    expectedTokens "Static_Length => 1, Dynamic_Seen => False, Nonliteral_Seen => True, Empty_Value => False, Reference => Target, Operands => Low.Operands + 1, Reads => Low.Reads," ++
    expectedTokens "First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (1)); end if; Following := Take_Token (Text, Low.After, Range_Delimiter); if Following = 0 then" ++
    expectedTokens "return Invalid_Value; end if; High :=") ++
  ImageAtom.integerCall "following" ++ (expectedTokens "; Following := Take_Token (Text, High.After, Right_Parenthesis); if Following <= Position or else Scalars.Is_Empty (High.Bounds) or else Low.Operands + High.Operands" ++
    expectedTokens ">= Max_Expression_Operands or else Scalars.Wide (Low.Bounds.Upper) - Scalars.Wide (High.Bounds.Lower) > Scalars.Maximum or else ((not Low.Static or else not" ++
    expectedTokens "High.Static) and then Guarded_At (Text, Context_First, Position, 0, False, False)) or else (Low.Bounds.Lower <= High.Bounds.Upper and then (Low.Bounds.Lower <" ++
    expectedTokens "Names.Items (Target).First_Index or else High.Bounds.Upper > Names.Items (Target).Last_Index)) then return Invalid_Value; end if; Minimum := Scalars.Wide'Max (0," ++
    expectedTokens "(Scalars.Wide (High.Bounds.Lower) - Scalars.Wide (Low.Bounds.Upper)) + 1); Maximum := Scalars.Wide'Max (0, (Scalars.Wide (High.Bounds.Upper) - Scalars.Wide" ++
    expectedTokens "(Low.Bounds.Lower)) + 1); if Maximum > Scalars.Wide (Max_Source_Length) then return Invalid_Value; end if; return (After => Following, Value_First => 0," ++
    expectedTokens "Minimum_Length => Capacity_Value (Minimum), Static_Length => Capacity_Value (Maximum), Dynamic_Seen => False, Nonliteral_Seen => True, Empty_Value => False," ++
    expectedTokens "Reference => Target, Operands => (Low.Operands + High.Operands) + 1, Reads => Scalar_Expressions.Union_Reads (Low.Reads, High.Reads), First_Index => Low.Bounds," ++
    expectedTokens "Last_Index => High.Bounds); end Indexed_At;")

def header := (expectedTokens "(Text : String; Position : Literal_Position; Names : Binding_Environment; Scalar_Names : Scalar_Expressions.Environment; Arrays : Array_Bindings.Metadata; Initials :" ++
    expectedTokens "Array_Bindings.Element_Array; Elaborating, Character_Element : Boolean; Context_First : Cursor := 1; Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count :" ++
    expectedTokens "Scalar_Expressions.Binding_Count := 0; Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy :=" ++
    expectedTokens "Ordinary_Input) return Value_Result")

structure Checked (tokens : List String) : Prop where
  header : functionHeader "indexed_at" "is" tokens = some IndexedAtom.header
  body : BooleanDeclarationNative.SourceChecks.ordinaryFunction "indexed_at" tokens = some bodyTokens

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.IndexedAtom
