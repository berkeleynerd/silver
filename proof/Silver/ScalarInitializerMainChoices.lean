module

public import Silver.ScalarInitializerMainDispatch

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainDispatch
open Occurrence Predicate Compose ExpressionFunctions

/-- This is the function/prefix environment at this declaration, before any
new name from the declaration has entered visibility. -/
def objectScope (state : ParserState) (info : PackageBindings.Metadata) (prior : Prefix) : Scope :=
  ⟨localLayout, mainCatalog state info, prior.bodies, []⟩

inductive ObjectKind | integer | array | boolean | character | string

abbrev ObjectAt (file : OriginalFile) (arguments : Bool) (state : ParserState)
    (facts : Facts) (ctx : EntryContext) (scope : Scope) (g : StoredReaders file) :=
  {r : StoredObject // r.ReadBy file arguments state facts ctx scope g}

/-- Retain the full reading selected by the original helper, including its
cells, source span, and the reached expression tree. -/
def ObjectKind.read (file : OriginalFile) (arguments : Bool) (state : ParserState) (facts : Facts)
    (ctx : EntryContext) (scope : Scope) (g : StoredReaders file) :
    ObjectKind → Option (ObjectAt file arguments state facts ctx scope g)
  | .integer => match h : readIntegerDeclaration file arguments state facts ctx scope g.integers with
    | none => none
    | some r => some ⟨.integer r, h⟩
  | .array => match h : readArrayDeclaration file arguments state facts ctx scope g.integers g.booleans with
    | none => none
    | some r => some ⟨.array r, h⟩
  | .boolean => match h : readBooleanDeclaration file arguments state facts ctx scope g.booleans with
    | none => none
    | some r => some ⟨.boolean r, h⟩
  | .character => match h : readTextObject file arguments state facts ctx scope .character g.integers with
    | none => none
    | some r => some ⟨.text .character r, h⟩
  | .string => match h : readTextObject file arguments state facts ctx scope .string g.integers with
    | none => none
    | some r => some ⟨.text .string r, h⟩

def project (control : α → ParserState) : Option α → ParserState
  | none => invalidState
  | some value => control value

inductive Choice (α : Type) where
  | function (state : ParserState)
  | procedure (state : ParserState)
  | typeDecl (kind : MainType) (state : ParserState)
  | object (reading : α)

def Choice.control (object : α → ParserState) : Choice α → ParserState
  | .function state | .procedure state | .typeDecl _ state => state
  | .object r => object r

def candidate (functions : Mixed.FunctionBodyNative.Calls) (procedures : Mixed.ProcedureBodyNative.Calls)
    (text : Source) (state : ParserState) (arguments : Bool) (read : ObjectKind → Option α) :
    Arm → Option (Choice α)
  | .function => some (.function (Mixed.FunctionBodyNative.declaration functions text state arguments))
  | .procedure => some (.procedure (Mixed.ProcedureBodyNative.declaration procedures text state arguments))
  | .arrayType => some (.typeDecl .array (arrayTypeDeclarationAt text state arguments))
  | .subtype => some (.typeDecl .subtype (subtypeDeclarationAt text state arguments))
  | .integer => (read .integer).map .object
  | .array => (read .array).map .object
  | .boolean => (read .boolean).map .object
  | .character => (read .character).map .object

/-- A rejected native text alternative has no source row. The typed grammar
still supplies the complete original reading for each accepted alternative. -/
def ObjectKind.guarded (accepted : TextKind → Bool) (read : ObjectKind → Option α) : ObjectKind → Option α
  | .character => if accepted .character then read .character else none
  | .string => if accepted .string then read .string else none
  | kind => read kind

/-- Declaration_At chooses the arm once. Its implementation and its source
reading have the same priority, including the final String fallback. -/
def choose (functions : Mixed.FunctionBodyNative.Calls) (procedures : Mixed.ProcedureBodyNative.Calls)
    (text : Source) (state : ParserState) (arguments : Bool)
    (object : α → ParserState) (read : ObjectKind → Option α) : Option (Choice α) :=
  let row := candidate functions procedures text state arguments read
  match select (fun a => project (Choice.control object) (row a)) arms with
  | some a => row a
  | none => (read .string).map .object

noncomputable def read (file : OriginalFile) (arguments : Bool) (state : ParserState) (before : Facts)
    (ctx : EntryContext) (info : PackageBindings.Metadata) (prior : Prefix)
    (functions : Mixed.FunctionBodyNative.Calls) (procedures : Mixed.ProcedureBodyNative.Calls) (accepted : TextKind → Bool) :
    let s := objectScope state info prior
    Option (Choice (ObjectAt file arguments state before ctx s (storedReaders file ctx s state before))) :=
  let s := objectScope state info prior
  let g := storedReaders file ctx s state before
  choose functions procedures file.prefixBytes state arguments
    (fun r : ObjectAt file arguments state before ctx s g => r.val.control file state (s.caller ctx before))
    (ObjectKind.guarded accepted (ObjectKind.read file arguments state before ctx s g))

/-- Each of these equations concerns a primitive object helper at this one
original file/cursor and its actual Main_Catalog. The surrounding statement
can recover its complete native state on both success and failure. -/
structure ObjectResults (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool)
    (info : PackageBindings.Metadata) (object : α → ParserState) (read : ObjectKind → Option α) : Prop where
  integer : calls.integer text state arguments (mainCatalog state info) = project object (read .integer)
  array : calls.array text state arguments (mainCatalog state info) = project object (read .array)
  boolean : calls.boolean text state arguments (mainCatalog state info) = project object (read .boolean)
  character : calls.character text state arguments (mainCatalog state info) = project object (read .character)
  string : calls.string text state arguments (mainCatalog state info) = project object (read .string)

private theorem project_object (control : α → ParserState) (value : Option α) :
    project (Choice.control control) (value.map Choice.object) = project control value := by
  cases value <;> rfl

attribute [local irreducible] Mixed.FunctionBodyNative.declaration Mixed.ProcedureBodyNative.declaration
  arrayTypeDeclarationAt subtypeDeclarationAt

theorem ObjectResults.arms {calls text state arguments info} {object : α → ParserState} {read : ObjectKind → Option α}
    (native : ObjectResults calls text state arguments info object read) :
    Arm.read calls text state arguments (mainCatalog state info) = fun a => project (Choice.control object)
      (candidate calls.function calls.procedure text state arguments read a) := by
  funext a
  cases a with
  | function | procedure | arrayType | subtype => rfl
  | integer => exact native.integer.trans (project_object object _).symm
  | array => exact native.array.trans (project_object object _).symm
  | boolean => exact native.boolean.trans (project_object object _).symm
  | character => exact native.character.trans (project_object object _).symm

theorem declaration_choice {calls text state arguments info} {object : α → ParserState} {read : ObjectKind → Option α}
    (native : ObjectResults calls text state arguments info object read) :
    declaration calls text state arguments info =
      project (Choice.control object) (choose calls.function calls.procedure text state arguments object read) := by
  let row := candidate calls.function calls.procedure text state arguments read
  change (match select _ arms with
    | some a => Arm.read calls text state arguments (mainCatalog state info) a
    | none => calls.string text state arguments (mainCatalog state info)) =
    project (Choice.control object) (match select (fun a => project (Choice.control object) (row a)) arms with
      | some a => row a | none => (read .string).map .object)
  rw [native.arms, native.string]
  cases select (fun a => project (Choice.control object) (row a)) arms with
  | some a => rfl
  | none => exact (project_object object _).symm

theorem select_succeeds {f : Arm → ParserState} {xs : List Arm} {a : Arm} (found : select f xs = some a) :
    (f a).position ≠ 0 := by
  induction xs with
  | nil => cases found
  | cons head tail ih =>
    change (if (f head).position ≠ 0 then some head else select f tail) = some a at found
    split at found
    · cases found; assumption
    · exact ih found

theorem select_type {f : Arm → ParserState} {a : Arm} (found : select f arms = some a)
    (kind : a = .arrayType ∨ a = .subtype) :
    (if (f .arrayType).position ≠ 0 then some (MainType.array, f .arrayType)
     else if (f .subtype).position ≠ 0 then some (MainType.subtype, f .subtype) else none) =
      some (if a = .arrayType then MainType.array else .subtype, f a) := by
  obtain rfl | rfl := kind
  · rw [ite_eq_left (select_succeeds found)]
    rfl
  · have noArray : ¬(f .arrayType).position ≠ 0 := by
      intro array
      change (if (f .function).position ≠ 0 then some Arm.function else
        if (f .procedure).position ≠ 0 then some Arm.procedure else
        if (f .arrayType).position ≠ 0 then some Arm.arrayType else _) = some Arm.subtype at found
      rw [ite_eq_left array] at found
      split at found
      · contradiction
      · split at found <;> contradiction
    rw [ite_eq_right noArray, ite_eq_left (select_succeeds found)]
    rfl

def Choice.FromAt (functions : Mixed.FunctionBodyNative.Calls) (procedures : Mixed.ProcedureBodyNative.Calls)
    (text : Source) (state : ParserState) (arguments : Bool) : Choice α → Prop
  | .function next => next = Mixed.FunctionBodyNative.declaration functions text state arguments ∧ next.position ≠ 0
  | .procedure next => next = Mixed.ProcedureBodyNative.declaration procedures text state arguments ∧ next.position ≠ 0
  | .typeDecl kind next => readMainType text arguments state = some (kind, next)
  | .object _ => True

theorem choose_source {functions procedures text state arguments} {object : α → ParserState} {read result}
    (chosen : choose functions procedures text state arguments object read = some result) :
    result.FromAt functions procedures text state arguments := by
  let row := candidate functions procedures text state arguments read
  let control := fun a => project (Choice.control object) (row a)
  change (match select control arms with | some a => row a | none => (read .string).map .object) = some result at chosen
  cases selected : select control arms with
  | none =>
    rw [selected] at chosen
    obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp chosen
    trivial
  | some a =>
    rw [selected] at chosen
    have positive := select_succeeds selected
    cases a with
    | function | procedure => cases chosen; exact ⟨rfl, positive⟩
    | arrayType =>
      cases chosen
      exact select_type selected (.inl rfl)
    | subtype =>
      cases chosen
      exact select_type selected (.inr rfl)
    | integer | array | boolean | character =>
      obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp chosen
      trivial

end Silver.ScalarFunctions.Initializers.MainDispatch
