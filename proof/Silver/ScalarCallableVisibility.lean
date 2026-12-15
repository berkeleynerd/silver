module

public import Silver.ScalarCallOccurrence
public import Silver.ComposeDeclarationAdmission
public import Silver.PackageBindings

@[expose] public section

/-! Call heads resolve against one visible declaration prefix. Original
identifier spans, masking, active formals and object tables determine whether
the local or package prefix can supply the head. -/
namespace Silver.ScalarFunctions.Visibility
open Occurrence PackageBindings

inductive Role | noUserCalls | main | closedLocal | packageRoutine | protectedAction
  deriving DecidableEq

structure Catalog where
  role : Role
  locals : FunctionBindings.Metadata
  library : PackageBindings.Metadata
  subtypes : IntegerSubtypes.Environment
  formals : List NameSpan
  allowsProtectedCalls : Bool := false

def ObjectsAbsent (text : Source) (names : Compose.BindingEnvironment)
    (scalars : ScalarExpression.Environment) (booleans : BooleanBindings.Environment)
    (arrays : ArrayBindings.Metadata) (types : ArrayBindings.TypeEnvironment)
    (subtypes : IntegerSubtypes.Environment) (name : NameSpan) : Prop :=
  Compose.lookupName text names name.first name.after = 0 ∧
  ScalarExpression.lookup text scalars name.first name.after = 0 ∧
  BooleanBindings.lookup text booleans name.first name.after = 0 ∧
  ArrayBindings.lookup text arrays name.first name.after = 0 ∧
  ArrayBindings.lookupType text types name.first name.after = 0 ∧
  IntegerSubtypes.lookup text subtypes name.first name.after = 0

theorem newName_objects_absent {text : Source} {state : Compose.ParserState} {name : NameSpan}
    {arguments : Bool} (accepted : Compose.newNameAllowed text state name.first name.after arguments = true) :
    ObjectsAbsent text state.names state.scalarNames state.booleanNames state.arrayNames.names
      state.arrayNames.types state.subtypeNames name := by
  simp only [Compose.newNameAllowed, Bool.and_eq_true, decide_eq_true_eq] at accepted
  unfold ObjectsAbsent
  grind only

def hidden (text : Text) (ctx : Predicate.ParseContext) (catalog : Catalog) (name mask : NameSpan) : Bool :=
  !validName text name || sameName text name ⟨ctx.maskFirst, ctx.maskAfter⟩ || sameName text name mask ||
    decide (Compose.lookupName text.bytes ctx.names name.first name.after ≠ 0) ||
    decide (ScalarExpression.lookup text.bytes ctx.scalarNames name.first name.after ≠ 0) ||
    decide (BooleanBindings.lookup text.bytes ctx.booleanNames name.first name.after ≠ 0) ||
    decide (ArrayBindings.lookup text.bytes ctx.arrayNames name.first name.after ≠ 0) ||
    decide (ArrayBindings.lookupType text.bytes ctx.arrayTypes name.first name.after ≠ 0) ||
    decide (IntegerSubtypes.lookup text.bytes catalog.subtypes name.first name.after ≠ 0) ||
    catalog.formals.any (sameName text name)

def Clear (text : Text) (ctx : Predicate.ParseContext) (catalog : Catalog) (name mask : NameSpan) : Prop :=
  validName text name = true ∧ sameName text name ⟨ctx.maskFirst, ctx.maskAfter⟩ = false ∧
    sameName text name mask = false ∧ ObjectsAbsent text.bytes ctx.names ctx.scalarNames ctx.booleanNames
      ctx.arrayNames ctx.arrayTypes catalog.subtypes name ∧
    ∀ formal ∈ catalog.formals, sameName text name formal = false

theorem hidden_false_iff {text ctx catalog name mask} :
    hidden text ctx catalog name mask = false ↔ Clear text ctx catalog name mask := by
  simp only [hidden, Clear, ObjectsAbsent, Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not, ne_eq, Decidable.not_not, List.any_eq_false, Bool.not_eq_true, and_assoc]

def newest (matchesName : Nat → Bool) : Nat → Nat
  | 0 => 0
  | limit + 1 => if matchesName (limit + 1) then limit + 1 else newest matchesName limit

/-- The selected declaration has the spelling, and every later active
declaration has a different one. Inactive physical slots cannot win. -/
structure Latest (matchesName : Nat → Bool) (limit index : Nat) : Prop where
  positive : 0 < index
  active : index ≤ limit
  spelling : matchesName index = true
  later : ∀ other, index < other → other ≤ limit → matchesName other = false

theorem newest_iff {matchesName : Nat → Bool} {limit index : Nat} (positive : 0 < index) :
    newest matchesName limit = index ↔ Latest matchesName limit index := by
  induction limit with
  | zero =>
    constructor
    · intro found
      change 0 = index at found
      omega
    · intro selected
      have := selected.active
      omega
  | succ limit ih =>
    by_cases matched : matchesName (limit + 1) = true
    · rw [newest, ite_eq_left matched]
      constructor
      · rintro rfl
        exact ⟨positive, Nat.le_refl _, matched, fun other above within => by omega⟩
      · intro selected
        have active := selected.active
        apply Classical.byContradiction
        intro different
        have excluded := selected.later (limit + 1) (by omega) (Nat.le_refl _)
        simp [matched] at excluded
    · rw [newest, ite_eq_right matched, ih]
      have absent := Bool.eq_false_iff.mpr matched
      constructor
      · intro selected
        refine ⟨positive, Nat.le_trans selected.active (Nat.le_succ _), selected.spelling, ?_⟩
        intro other above within
        by_cases last : other = limit + 1
        · exact last ▸ absent
        · exact selected.later other above (by omega)
      · intro selected
        have active := selected.active
        have earlier : index ≤ limit := by
          apply Classical.byContradiction
          intro outside
          have last : index = limit + 1 := by omega
          exact matched (last ▸ selected.spelling)
        exact ⟨positive, earlier, selected.spelling, fun other above within =>
          selected.later other above (Nat.le_trans within (Nat.le_succ _))⟩

def localName (text : Source) (catalog : FunctionBindings.Metadata) (name : NameSpan) (index : Nat) : Bool :=
  let item := FunctionBindings.signature catalog index
  Named.equalName text item.first item.after name.first name.after

theorem lookupLocal_newest (text : Source) (catalog : FunctionBindings.Metadata) (name : NameSpan)
    (valid : 0 < name.first ∧ name.first < name.after) (limit : Nat) :
    FunctionBindings.lookupFrom text catalog name.first name.after limit = newest (localName text catalog name) limit := by
  have good : ¬(name.first = 0 ∨ name.after ≤ name.first) := by omega
  induction limit with
  | zero => rfl
  | succ limit ih =>
    rw [FunctionBindings.lookupFrom, newest, ite_eq_right good, ih]
    rfl

def packageName (text : Text) (lib : PackageBindings.Metadata) (name : NameSpan) (index : Nat) : Bool :=
  sameName text (lib.routineAt index).specName name

theorem lookupPackage_newest (text : Text) (lib : PackageBindings.Metadata) (name : NameSpan) (limit : Nat) :
    PackageBindings.lookupFrom text name (fun i => (lib.routineAt i).specName) limit =
      newest (packageName text lib name) limit := by
  induction limit with
  | zero => rfl
  | succ limit ih =>
    rw [PackageBindings.lookupFrom, newest, ih]
    rfl

def member (ref : QualifiedNames.Reference) : NameSpan := ⟨ref.first, ref.after⟩
def qualifier (ref : QualifiedNames.Reference) : NameSpan := ⟨ref.qualifierFirst, ref.qualifierAfter⟩

inductive Prefix | localFunctions | packageFunctions
  deriving DecidableEq

def selectPrefix (text : Text) (ctx : Predicate.ParseContext) (catalog : Catalog) (mask : NameSpan)
    (ref : QualifiedNames.Reference) : Option Prefix :=
  if ref.after = 0 then none
  else if ref.qualifierFirst = 0 then
    if hidden text ctx catalog (member ref) mask then none else
      match catalog.role with
      | .main | .closedLocal => some .localFunctions
      | .packageRoutine => some .packageFunctions
      | .noUserCalls | .protectedAction => none
  else if catalog.role = .main ∧
      sameName text (qualifier ref) ⟨catalog.library.nameFirst, catalog.library.nameAfter⟩ = true ∧
      hidden text ctx catalog (qualifier ref) mask = false then some .packageFunctions else none

def VisiblePrefix (text : Text) (ctx : Predicate.ParseContext) (catalog : Catalog) (mask : NameSpan)
    (ref : QualifiedNames.Reference) (pre : Prefix) : Prop :=
  ref.after ≠ 0 ∧
  match catalog.role, pre with
  | .main, .localFunctions | .closedLocal, .localFunctions | .packageRoutine, .packageFunctions =>
    ref.qualifierFirst = 0 ∧ Clear text ctx catalog (member ref) mask
  | .main, .packageFunctions =>
    ref.qualifierFirst ≠ 0 ∧ sameName text (qualifier ref) ⟨catalog.library.nameFirst, catalog.library.nameAfter⟩ = true ∧
      Clear text ctx catalog (qualifier ref) mask
  | _, _ => False

theorem selectPrefix_iff (text ctx catalog mask ref pre) :
    selectPrefix text ctx catalog mask ref = some pre ↔ VisiblePrefix text ctx catalog mask ref pre := by
  cases role : catalog.role <;> cases pre <;>
    by_cases after : ref.after = 0 <;> by_cases bare : ref.qualifierFirst = 0 <;>
    simp [selectPrefix, VisiblePrefix, role, after, bare, ← hidden_false_iff]

def nonzeroIndex (index : Nat) : Option Nat := if index = 0 then none else some index

theorem newest_index {matchesName : Nat → Bool} {limit index : Nat} :
    nonzeroIndex (newest matchesName limit) = some index ↔ Latest matchesName limit index := by
  constructor
  · intro found
    unfold nonzeroIndex at found
    split at found
    · contradiction
    · rename_i positive
      have equal := Option.some.inj found
      exact (newest_iff (by omega)).mp equal
  · intro visible
    have found := (newest_iff visible.positive).mpr visible
    simp [nonzeroIndex, found, Nat.ne_of_gt visible.positive]

def pick (text : Text) (catalog : Catalog) (ref : QualifiedNames.Reference) : Prefix → Option Callee
  | .localFunctions =>
    (nonzeroIndex (FunctionBindings.lookup text.bytes catalog.locals ref.first ref.after)).map Callee.localFunction
  | .packageFunctions =>
    (nonzeroIndex (PackageBindings.lookupRoutine text catalog.library (member ref) true)).bind fun index =>
      if catalog.library.protectedRoutineCount < index ∧ (catalog.library.routineAt index).kind = .function then some (.packageFunction index) else none

def Selected (text : Text) (catalog : Catalog) (ref : QualifiedNames.Reference) : Prefix → Callee → Prop
  | .localFunctions, .localFunction index =>
    Latest (localName text.bytes catalog.locals (member ref)) catalog.locals.items.length index
  | .packageFunctions, .packageFunction index =>
    Latest (packageName text catalog.library (member ref)) catalog.library.completed index ∧
      catalog.library.protectedRoutineCount < index ∧ (catalog.library.routineAt index).kind = .function
  | _, _ => False

theorem pick_iff (text : Text) (catalog : Catalog) (ref : QualifiedNames.Reference)
    (valid : 0 < ref.first ∧ ref.first < ref.after) (pre : Prefix) (callee : Callee) :
    pick text catalog ref pre = some callee ↔ Selected text catalog ref pre callee := by
  cases pre with
  | localFunctions =>
    have lookup : FunctionBindings.lookup text.bytes catalog.locals ref.first ref.after =
        newest (localName text.bytes catalog.locals (member ref)) catalog.locals.items.length :=
      lookupLocal_newest text.bytes catalog.locals (member ref) valid _
    cases callee <;> simp [pick, lookup, Option.map_eq_some_iff, Selected, newest_index]
  | packageFunctions =>
    have lookup : PackageBindings.lookupRoutine text catalog.library (member ref) true =
        newest (packageName text catalog.library (member ref)) catalog.library.completed :=
      lookupPackage_newest text catalog.library (member ref) _
    cases callee <;> simp [pick, lookup, Option.bind_eq_some_iff, Selected, newest_index]

def readHead (text : Text) (ctx : Predicate.ParseContext) (catalog : Catalog) (mask : NameSpan)
    (position : Nat) : Option (Callee × Nat) :=
  let ref := QualifiedNames.read text.bytes position
  (selectPrefix text ctx catalog mask ref).bind fun pre =>
    (pick text catalog ref pre).map fun callee => (callee, ref.after)

def HeadAt (text : Text) (ctx : Predicate.ParseContext) (catalog : Catalog) (mask : NameSpan)
    (position : Nat) (callee : Callee) (after : Nat) : Prop :=
  ∃ ref pre, QualifiedNames.At text.bytes position ref ∧ VisiblePrefix text ctx catalog mask ref pre ∧
    Selected text catalog ref pre callee ∧ ref.after = after

theorem readHead_iff {text : Text} {ctx catalog mask position callee after}
    (bound : position ≤ text.bytes.length + 1) :
    readHead text ctx catalog mask position = some (callee, after) ↔ HeadAt text ctx catalog mask position callee after := by
  constructor
  · intro found
    simp only [readHead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
    obtain ⟨pre, which, chosen, picked, pair⟩ := found
    cases pair
    have visible := (selectPrefix_iff _ _ _ _ _ _).mp which
    have spans := QualifiedNames.read_success text.bytes position bound visible.1
    exact ⟨_, pre, QualifiedNames.read_sound _ _ visible.1, visible,
      (pick_iff _ _ _ ⟨spans.1, spans.2.1⟩ _ _).mp picked, rfl⟩
  · rintro ⟨ref, pre, source, visible, selected, rfl⟩
    have read := QualifiedNames.read_complete source
    have present : (QualifiedNames.read text.bytes position).after ≠ 0 := read ▸ visible.1
    have bounds := QualifiedNames.read_success text.bytes position bound present
    rw [read] at bounds
    have routed := (selectPrefix_iff _ _ _ _ _ _).mpr visible
    have picked := (pick_iff text catalog ref ⟨bounds.1, bounds.2.1⟩ pre callee).mpr selected
    simp only [readHead, read, routed, picked, Option.bind_some, Option.map_some]

theorem HeadAt.unique {text : Text} {ctx catalog mask position left right leftAfter rightAfter}
    (bounded : position ≤ text.bytes.length + 1)
    (first : HeadAt text ctx catalog mask position left leftAfter)
    (second : HeadAt text ctx catalog mask position right rightAfter) :
    left = right ∧ leftAfter = rightAfter := by
  exact Prod.mk.inj (Option.some.inj ((readHead_iff bounded).mpr first |>.symm.trans ((readHead_iff bounded).mpr second)))

end Silver.ScalarFunctions.Visibility
