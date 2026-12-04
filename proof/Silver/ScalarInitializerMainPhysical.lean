module

public import Silver.ScalarInitializerMainNativeSelection
public import Silver.ScalarInitializerNativeObjectCalls
public import Silver.ScalarInitializerPhysicalArrayObject

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Occurrence Predicate Compose MainDispatch MainWalk NativeObjects

abbrev State := NativeArrayObjects.State
abbrev Storage := ArrayBindings.InitializerCells.Storage

/-- Supply the original object and callable helpers at each reached physical
cell store. Main's source choices then preserve the native text rejection. -/
def program (r : Readers) (p : MainWalk.Program) : MainWalk.Program :=
  {p with nativeAt := fun cells => r.calls cells p.function p.procedure}

def Cursor.state (s : MainWalk.Cursor) : State := ⟨s.parser, s.facts.cells⟩

def array (readers : Readers) (text : Source) (s : State) (arguments : Bool) (catalog : Visibility.Catalog) :=
  PhysicalArrayHeaders.object readers.integer readers.conditionModel text s.control s.cells arguments catalog

def calls (r : Readers) (cells : Storage) (functions : Mixed.FunctionBodyNative.Calls) (procedures : Mixed.ProcedureBodyNative.Calls) : MainDispatch.Calls :=
  {r.calls cells functions procedures with array := fun t s a catalog => (array r t ⟨s, cells⟩ a catalog).control}

/-- Declaration_At tests each arm on the old state. Only the successful
array arm installs an updated interval pool. Invalid_State resets it. -/
def declaration (readers : Readers) (functions : Mixed.FunctionBodyNative.Calls) (procedures : Mixed.ProcedureBodyNative.Calls)
    (text : Source) (s : State) (arguments : Bool) (library : PackageBindings.Metadata) : State :=
  let calls := calls readers s.cells functions procedures
  let catalog := mainCatalog s.control library
  let get := Arm.read calls text s.control arguments catalog
  let selected := select get arms
  let result := match selected with
    | some a => get a
    | none => calls.string text s.control arguments catalog
  let cells := match selected with
    | some .array => (array readers text s arguments catalog).cells
    | _ => s.cells
  ⟨result, if result.position = 0 then NativeArrayObjects.invalid.cells else cells⟩

theorem declaration_control (r : Readers) (f : Mixed.FunctionBodyNative.Calls) (proc : Mixed.ProcedureBodyNative.Calls)
    (t : Source) (s : State) (a : Bool) (lib : PackageBindings.Metadata) :
    (declaration r f proc t s a lib).control = MainDispatch.declaration (calls r s.cells f proc) t s.control a lib := rfl

abbrev OperandInputs (r : Readers) (p : MainWalk.Program) (s : MainWalk.Cursor) :=
  NativeObjects.At r p.file s.parser s.facts p.context (p.scope s)
    (storedReaders p.file p.context (p.scope s) s.parser s.facts) (mainCatalog s.parser p.library) p.arguments (p.textAccepted s)

noncomputable abbrev readings (p : MainWalk.Program) (s : MainWalk.Cursor) := ObjectKind.guarded (p.textAccepted s)
  (ObjectKind.read p.file p.arguments s.parser s.facts p.context (p.scope s) (storedReaders p.file p.context (p.scope s) s.parser s.facts))

theorem objects {r p s} (input : OperandInputs r p s) (count : s.parser.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    ObjectResults (calls r s.facts.cells p.function p.procedure) p.file.prefixBytes s.parser p.arguments p.library
      (fun row : p.Object s => Control p.file s.parser s.facts p.context (p.scope s) row.val) (readings p s) := by
  have raw := input.objects p.arguments p.library p.function p.procedure
  exact ⟨raw.integer, (congrArg NativeArrayObjects.State.control (PhysicalArrayHeaders.object_eq _ _ _ _ _ _ _ count)).trans raw.array,
    raw.boolean, raw.character, raw.string⟩

attribute [local irreducible] readIntegerDeclaration readArrayDeclaration readBooleanDeclaration readTextObject storedReaders

private def arrayObject : StoredObject → Bool
  | .array _ => true
  | _ => false

private def arrayKind : ObjectKind → Bool
  | .array => true
  | _ => false

private theorem kindOfReading (p : MainWalk.Program) (s : MainWalk.Cursor) (kind : ObjectKind) :
    ((readings p s kind).map (fun row => arrayObject row.val)).getD (arrayKind kind) = arrayKind kind := by
  cases kind <;> simp only [readings, ObjectKind.guarded, ObjectKind.read] <;> repeat' first | rfl | split

private theorem objectCells {r : Readers} {p : MainWalk.Program} {s : MainWalk.Cursor} (input : OperandInputs r p s)
    (count : s.parser.scalarNames.length ≤ ArrayBindings.scalarLimit)
    {row : p.Object s} (kind : ObjectKind) (parsed : readings p s kind = some row) :
    (row.val.after p.file s.parser (p.scope s) p.context s.facts).cells =
      match kind with
      | .array => (array r p.file.prefixBytes (Cursor.state s) p.arguments (mainCatalog s.parser p.library)).cells
      | _ => s.facts.cells := by
  have tag := kindOfReading p s kind
  rw [parsed] at tag
  change arrayObject row.val = arrayKind kind at tag
  rw [NativeArrayReads.nextCells]
  cases identity : row.val with
  | integer value | boolean value | text _ value =>
    rw [identity] at tag
    cases kind with
    | array => exact False.elim (Bool.false_ne_true tag)
    | integer | boolean | character | string => rfl
  | array value =>
    rw [identity] at tag
    have selected : kind = .array := by cases kind <;> first | rfl | cases tag
    subst kind
    have read := row.property
    rw [identity] at read
    have physical := NativeArrayReads.source p.file p.arguments s.parser s.facts p.context (p.scope s)
      (storedReaders p.file p.context (p.scope s) s.parser s.facts) (mainCatalog s.parser p.library)
      input.arrayInteger input.arrayBoolean
    change readArrayDeclaration _ _ _ _ _ _ _ _ = some value at read
    rw [read] at physical
    exact (congrArg NativeArrayObjects.State.cells ((PhysicalArrayHeaders.object_eq _ _ _ _ _ _ _ count).trans physical)).symm

def cellsOf (p : MainWalk.Program) (s : MainWalk.Cursor) : Choice (p.Object s) → Storage
  | .object row => (row.val.after p.file s.parser (p.scope s) p.context s.facts).cells
  | _ => s.facts.cells

def nextState (p : MainWalk.Program) (s : MainWalk.Cursor) (choice : Choice (p.Object s)) : State :=
  ⟨choice.control (fun r => Control p.file s.parser s.facts p.context (p.scope s) r.val), cellsOf p s choice⟩

/-- Recover both fields of the physical source result, even when the array
operand occurs after earlier declarations which captured nonsingleton cells. -/
theorem chosen {r p s} (input : OperandInputs r p s) (count : s.parser.scalarNames.length ≤ ArrayBindings.scalarLimit)
    {choice : Choice (p.Object s)} (parsed : p.choose s = some choice)
    (positive : (nextState p s choice).control.position ≠ 0) :
    declaration r p.function p.procedure p.file.prefixBytes (Cursor.state s) p.arguments p.library = nextState p s choice := by
  let calls := calls r s.facts.cells p.function p.procedure
  let object := fun row : p.Object s => Control p.file s.parser s.facts p.context (p.scope s) row.val
  let candidate := MainDispatch.candidate p.function p.procedure p.file.prefixBytes s.parser p.arguments (readings p s)
  let projected := fun a => project (Choice.control object) (candidate a)
  let get := Arm.read calls p.file.prefixBytes s.parser p.arguments (mainCatalog s.parser p.library)
  have objects := objects input count
  have armsEqual : get = projected := objects.arms
  have eqControl := declaration_choice objects
  change MainDispatch.declaration calls p.file.prefixBytes s.parser p.arguments p.library =
    project (Choice.control object) (p.choose s) at eqControl
  rw [parsed] at eqControl
  change MainDispatch.declaration calls p.file.prefixBytes s.parser p.arguments p.library = choice.control object at eqControl
  have eqCells : (match select get arms with
      | some .array => (array r p.file.prefixBytes (Cursor.state s) p.arguments (mainCatalog s.parser p.library)).cells
      | _ => s.facts.cells) = cellsOf p s choice := by
    rw [armsEqual]
    change (match select projected arms with | some a => candidate a | none => ((readings p s) .string).map Choice.object) = some choice at parsed
    cases found : select projected arms with
    | none =>
      rw [found] at parsed
      obtain ⟨row, atString, rfl⟩ := Option.map_eq_some_iff.mp parsed
      exact (objectCells input count .string atString).symm
    | some arm =>
      rw [found] at parsed
      cases arm with
      | function | procedure | arrayType | subtype => cases parsed; rfl
      | integer | array | boolean | character =>
        obtain ⟨row, read, rfl⟩ := Option.map_eq_some_iff.mp parsed
        exact (objectCells input count _ read).symm
  change (⟨MainDispatch.declaration calls p.file.prefixBytes s.parser p.arguments p.library,
    if (MainDispatch.declaration calls p.file.prefixBytes s.parser p.arguments p.library).position = 0 then _ else _⟩ : State) = _
  change (choice.control object).position ≠ 0 at positive
  rw [eqControl, ite_eq_right positive]
  exact congrArg (NativeArrayObjects.State.mk (choice.control object)) eqCells

theorem step {r p s next row checks} (input : OperandInputs r p s) (count : s.parser.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (source : MainWalk.Step p s next row checks)
    (positive : next.parser.position ≠ 0) :
    declaration r p.function p.procedure p.file.prefixBytes (Cursor.state s) p.arguments p.library = Cursor.state next := by
  cases source with
  | object _ selected | typeDecl selected | ordinary _ _ selected _ _ | procedure _ _ selected _ _ | expression _ selected =>
    exact chosen input count selected positive

end Silver.ScalarFunctions.Initializers.MainPhysical
