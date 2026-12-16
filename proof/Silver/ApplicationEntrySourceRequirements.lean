module

public import Silver.ApplicationEntryNative
public import Silver.ApplicationPackageNamesImports
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ApplicationPackageNames.EntryNative
open Silver.SourceBridge (expectedTokens functionHeader expressionDeclaration)
open Silver.Compose.BooleanDeclarationNative.SourceChecks (ordinaryFunction)

def pre := expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length"

def bounded := pre ++ expectedTokens "and then Position <= Text'Last + 1, Post =>"

def cursorHeader := expectedTokens "(Text : String; Position : Literal_Position) return"
def metadataHeader := expectedTokens "(Text : String; Info : Packages.Metadata) return Boolean"

def introHeader := cursorHeader ++ ["literal_position"] ++ bounded ++
  expectedTokens "Procedure_Or_Entry'Result <= Text'Last + 1"
def guardHeader := cursorHeader ++ ["packages", ".", "name_span"] ++ pre ++
  expectedTokens ", Post => Barrier_Name'Result.After <= Text'Last + 1"
def afterHeader := expectedTokens
  "(Text : String; Position : Literal_Position; Item : Packages.Routine; Completing : Boolean) return Literal_Position"

open Compose PackageBindings
open Compose.Expressions (ValidText ValidCursor)

/-- Instantiate the typed calls with the same lexical and lookup operations
as the package readers. Direct cursor preconditions are needed only for
the initial call to Take_Token. The repeated keyword and guard-name scans tolerate
any metadata cursor, including zero and positions beyond the unit. -/
def Interpreted : Prop :=
  ∀ (imports : ApplicationPackageImports.Imports)
    (readType : Source → ParserState → Nat → FunctionTypeResult)
    (s : Source), ValidText s →
    let calls := functions (Native.importedCalls imports readType)
    (∀ pos, ValidCursor s pos →
      introducer.eval calls (locals s pos) = procedureOrEntry tokenAfter s pos) ∧
    (∀ pos, isEntry.eval calls (locals s pos) = entryAt s pos) ∧
    (∀ pos, guardName.eval calls (locals s pos) = barrierName s pos) ∧
    (∀ pos item completing,
      after.eval calls (locals s pos {} item completing) = afterBarrier s pos item completing) ∧
    (∀ table, free.eval calls (locals s 0 table) = entryFree s table) ∧
    (∀ table, check.eval calls (locals s 0 table) = validTaskEntries s table)

theorem interpreted : Interpreted := by
  intro imports readType s valid
  have primitive := Native.imported_primitives imports readType
  exact ⟨introducer_eq primitive valid, isEntry_eq primitive valid, guardName_eq primitive valid,
    after_eq _ s, free_eq _ s, check_eq primitive s⟩

/-- Each named function must be unique in the unit. Retain all of the
contracts, including postfix aspects on the expression functions. -/
structure Checked (tokens : List String) : Prop where
  wellTyped : WellFormed ∧ Scoped
  meaning : Interpreted
  introSpec : functionHeader "procedure_or_entry" "is" tokens = some introHeader
  introBody : ordinaryFunction "procedure_or_entry" tokens = some (introducer.render names)
  entrySpec : functionHeader "entry_at" "is" tokens = some (cursorHeader ++ ["boolean"])
  entryBody : expressionDeclaration "entry_at" tokens = some (isEntry.render names, pre)
  guardSpec : functionHeader "barrier_name" "is" tokens = some guardHeader
  guardBody : ordinaryFunction "barrier_name" tokens = some (guardName.render names)
  afterSpec : functionHeader "after_barrier" "is" tokens = some afterHeader
  afterBody : expressionDeclaration "after_barrier" tokens =
    some (after.render names, bounded ++ expectedTokens "After_Barrier'Result <= Text'Last + 1")
  freeSpec : functionHeader "entry_free" "is" tokens = some metadataHeader
  freeBody : expressionDeclaration "entry_free" tokens = some (free.render names, pre)
  checkSpec : functionHeader "valid_task_entries" "is" tokens = some (metadataHeader ++ pre)
  checkBody : ordinaryFunction "valid_task_entries" tokens = some (check.render names)

end Silver.ApplicationPackageNames.EntryNative
