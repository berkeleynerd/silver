module

public import Silver.ScalarInitializerMainSourceExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed MainWalk

/-- The physical argument and declaration calls share their original parser
and cell storage. The argument declaration changes the text table alone. -/
noncomputable def fromHeader (file : OriginalFile) (schema : Packages.StateSchema) (globals : Integer.Analysis)
    (bits : Boolean.Analysis) (library : PackageBindings.Metadata) (arguments : Bool) (s : State) : State :=
  if s.control.position = 0 then NativeArrayObjects.invalid else
    if arguments then
      match readArgument file.prefixBytes s.control with
      | none => NativeArrayObjects.invalid
      | some (fallback, cursor) => declarations (originalMain file schema globals bits (some fallback) library) ⟨cursor, s.cells⟩
    else declarations (originalMain file schema globals bits none library) s

def ChosenArgument (text : Source) (entry : ParserState) : Bool → Option Source → Prop
  | false, option => option = none
  | true, some fallback => ∃ cursor, readArgument text entry = some (fallback, cursor)
  | true, none => False

theorem headerPresent {file schema globals bits library arguments s}
    (positive : (fromHeader file schema globals bits library arguments s).control.position ≠ 0) : s.control.position ≠ 0 := by
  intro zero
  have failed : fromHeader file schema globals bits library arguments s = NativeArrayObjects.invalid := ite_eq_left zero
  exact positive (congrArg (fun k : State => k.control.position) failed)

attribute [local irreducible] declarations readArgument

theorem sourceHeader {file : OriginalFile} {schema globals bits library} (valid : file.Valid)
    (textValid : Expressions.ValidText file.prefixBytes) (schemaValid : schema.Valid) (raw : Arguments.Runtime.Arguments)
    {s : MainWalk.Cursor} {stores : Stores} (arguments : Bool)
    (stored : StoredPrefix file (mainContext schema globals bits false) s.parser s.facts)
    (safe : s.functions.Valid schema) (previous : s.procedures.Valid)
    (frame : ∀ option, SourceFrame (originalMain file schema globals bits option library) s)
    (fit : ∀ option, s.facts.Fits (sourceMainInputs schema option raw) stores)
    (accepted : (fromHeader file schema globals bits library arguments (Cursor.state s)).control.position ≠ 0) :
    ∃ option final rows checks, ChosenArgument file.prefixBytes s.parser arguments option ∧
      AtBegin (originalMain file schema globals bits option library) (sourceMainInputs schema option raw) s.facts stores
        (fromHeader file schema globals bits library arguments (Cursor.state s)) final rows checks s.functions.routines := by
  have positive : s.parser.position ≠ 0 := headerPresent accepted
  cases arguments with
  | false =>
    have result : fromHeader file schema globals bits library false (Cursor.state s) =
        declarations (originalMain file schema globals bits none library) (Cursor.state s) := ite_eq_right positive
    rw [result] at accepted ⊢
    obtain ⟨final, rows, checks, reached, _⟩ := sourceElaboration (file := file) (schema := schema)
      (globals := globals) (bits := bits) (option := none) (library := library) (s := s) valid schemaValid raw
      ⟨stored, safe, previous⟩ (frame none) (fit none) accepted
    exact ⟨none, final, rows, checks, rfl, reached⟩
  | true =>
    cases selected : readArgument file.prefixBytes s.parser with
    | none =>
      have failed : fromHeader file schema globals bits library true (Cursor.state s) = NativeArrayObjects.invalid := by
        simp only [fromHeader, ite_eq_right positive, ↓reduceIte, Cursor.state, selected]
      exact False.elim (accepted (congrArg (fun k : State => k.control.position) failed))
    | some pair =>
      obtain ⟨fallback, cursor⟩ := pair
      have result : fromHeader file schema globals bits library true (Cursor.state s) =
          declarations (originalMain file schema globals bits (some fallback) library) ⟨cursor, s.facts.cells⟩ := by
        simp only [fromHeader, ite_eq_right positive, ↓reduceIte, Cursor.state, selected]
      rw [result] at accepted ⊢
      obtain ⟨final, rows, checks, reached⟩ := sourceWithArgument (file := file) (schema := schema)
        (globals := globals) (bits := bits) (library := library) (s := s) valid textValid schemaValid raw
        stored safe previous (frame (some fallback)) (fit (some fallback)) selected accepted
      exact ⟨some fallback, final, _, _, ⟨cursor, selected⟩, reached⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
