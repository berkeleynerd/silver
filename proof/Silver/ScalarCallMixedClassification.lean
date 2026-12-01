module

public import Silver.ScalarCallMixedBooleanExecution
public import Silver.ScalarCallMixedGroupMarks
public import Silver.ScalarPrecedenceGroupRuns

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open PackageBindings

inductive RelationKind | boolean | integer | string | character | length
  deriving DecidableEq, Repr

/-- Classify the operand after its leading parentheses. A Boolean mark inside
a postfix call or index belongs to the payload, as recorded by GroupScan. -/
def classificationStart (text : Source) (p : Nat) : Option Nat :=
  let opened := ScalarExpression.symbol text p 40
  if opened = 0 then some (Compose.skipAt text p)
  else if GroupScan.contains text opened .booleanOperator then none
  else if bounded : opened ≤ text.length + 1 then
    some (Compose.skipAt text (ScalarExpression.Precedence.openings text opened 0 bounded).position)
  else none

def objectKind (text : Source) (ctx : Predicate.ParseContext) (first : Nat) (ref : QualifiedNames.Reference) : RelationKind :=
  let array := ArrayBindings.lookup text ctx.arrayNames ref.first ref.after
  let string := Compose.lookupName text ctx.names ref.first ref.after
  if ref.qualifierFirst ≠ 0 then .boolean
  else if Named.nameIs text ref.first ref.after ("abs".toList.map Char.toNat) then .integer
  else if array ≠ 0 then if (ArrayBindings.binding ctx.arrayNames array).isBoolean then .boolean else .integer
  else if ArrayBindings.lookupType text ctx.arrayTypes ref.first ref.after ≠ 0 then .integer
  else if string ≠ 0 then
    if ((ctx.names.get string).getD {}).isCharacter then .character
    else
      let opened := ScalarExpression.symbol text ref.after 40
      if opened ≠ 0 ∧ GroupScan.contains text opened .indexRange = false then .character else .string
  else if Predicate.booleanAtomAfter text ctx first ≠ 0 then .boolean
  else if Named.nameIs text ref.first ref.after ("integer".toList.map Char.toNat) ∧ ScalarExpression.symbol text ref.after 39 ≠ 0 then .string
  else .boolean

def functionKind (catalog : Visibility.Catalog) (callee : Callee) : RelationKind :=
  match (sourceSignature catalog callee).resultKind with
  | .integer => .integer
  | .boolean => .boolean

def nameKind (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (first : Nat) : RelationKind :=
  let text := file.prefixBytes
  let ref := QualifiedNames.read text first
  if ref.after = 0 then .boolean
  else if ScalarExpression.lookup text ctx.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter ≠ 0 then .integer
  else if catalog.role = .noUserCalls then objectKind text ctx first ref
  else match Visibility.readHead file.text ctx catalog mask first with
    | some (callee, _) => functionKind catalog callee
    | none => objectKind text ctx first ref

def operandKind (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan) (p : Nat) :
    RelationKind :=
  let text := file.prefixBytes
  match classificationStart text p with
  | none => .boolean
  | some first =>
    let c := Cursor.byteAt text first
    if first = 0 ∨ first > text.length then .boolean
    else if (48 ≤ c ∧ c ≤ 57) ∨ c = 43 ∨ c = 45 then .integer
    else if c = 34 then .string
    else if c = 39 then .character
    else if Compose.fixedAfter text first "not" true ≠ 0 then .boolean
    else nameKind file ctx catalog mask first

def relationKind (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan) (p : Nat) :
    RelationKind :=
  if (Predicate.lengthAt file.prefixBytes ctx p false).after ≠ 0 then .length else operandKind file ctx catalog mask p

theorem nameKind_visible {file : OriginalFile} {ctx catalog mask first callee after}
    (bounded : first ≤ file.prefixBytes.length + 1) (head : Visibility.HeadAt file.text ctx catalog mask first callee after)
    (active : catalog.role ≠ .noUserCalls) (named : (QualifiedNames.read file.prefixBytes first).after ≠ 0)
    (ordinary : let ref := QualifiedNames.read file.prefixBytes first
      ScalarExpression.lookup file.prefixBytes ctx.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter = 0) :
    nameKind file ctx catalog mask first = functionKind catalog callee := by
  simp only [nameKind, named, ordinary, active, ↓reduceIte, ne_eq, not_true_eq_false, (Visibility.readHead_iff bounded).mpr head]

theorem marked_group {file : OriginalFile} {p} (opened : ScalarExpression.symbol file.prefixBytes p 40 ≠ 0)
    (contains : GroupScan.contains file.prefixBytes (ScalarExpression.symbol file.prefixBytes p 40) .booleanOperator = true)
    (ctx catalog mask) : operandKind file ctx catalog mask p = .boolean := by
  simp only [operandKind, classificationStart, opened, ↓reduceIte, contains]

/-- Exactly one original relation grammar can be chosen at a cursor, also on
raw contexts whose independently valid tables contain overlapping spellings. -/
def routed {text : Source} (kind : Nat → RelationKind) (readers : RelationKind → Grammar text BooleanOperand) : Grammar text BooleanOperand where
  read := fun p => (readers (kind p)).read p
  At := fun p value => ∃ choice, kind p = choice ∧ (readers choice).At p value
  recognizes := by
    intro p v bounded
    constructor
    · exact fun found => ⟨_, rfl, ((readers (kind p)).recognizes bounded).mp found⟩
    · rintro ⟨_, rfl, found⟩
      exact ((readers (kind p)).recognizes bounded).mpr found
  bounds := by
    rintro p v bounded ⟨choice, _, source⟩
    exact (readers choice).bounds bounded source

theorem routed_original {file : OriginalFile} {caller kind} {readers : RelationKind → Grammar file.prefixBytes BooleanOperand}
    (source : ∀ choice, (readers choice).Original caller ExpressionActual.boolean) :
    (routed kind readers).Original caller ExpressionActual.boolean := by
  rintro p value first bound ⟨choice, _, found⟩
  exact source choice first bound found

theorem routed_include {text : Source} {kind} {a b : RelationKind → Grammar text BooleanOperand} {lower}
    (source : ∀ choice, (a choice).IncludesFrom (b choice) lower) :
    (routed kind a).IncludesFrom (routed kind b) lower := by
  rintro p value first bound ⟨choice, same, found⟩
  exact ⟨choice, same, source choice first bound found⟩

end Silver.ScalarFunctions.Occurrence.Mixed
