module

public import Silver.ScalarInitializerMainLoop

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainWalk
open Occurrence Packages Predicate Compose ExpressionFunctions

def mainProgram (file : OriginalFile) (schema : StateSchema) (globals : Integer.Analysis) (bits : Boolean.Analysis)
    (option : Option Source) (library : PackageBindings.Metadata) (calls : MainDispatch.Calls) : Program :=
  ⟨file, option.isSome, mainContext schema globals bits option.isSome, library, fun _ => calls⟩

/-- The initial cursor of a single-file Main follows its actual header. Its
package and local namespaces and object storage are empty at that point. -/
def singleStart (position contextFirst : Nat) : Cursor :=
  ⟨{Compose.initialState with position, contextFirst}, emptyFacts, {}, .empty⟩

theorem single_ready (bytes : Source) (calls : MainDispatch.Calls) (position contextFirst : Nat) :
    Ready (mainProgram (.single bytes) [] .empty {} none {} calls) (singleStart position contextFirst) :=
  ⟨singleMainStoredPrefix bytes position contextFirst [] .empty {}, Prefix.empty_valid [], ScalarProcedures.Environment.empty_valid⟩

private theorem following_bound {text : Source} {header cursor fallback}
    (source : ArgumentAt text header fallback cursor) : cursor.position ≤ text.length + 1 := by
  cases source with
  | argument parts _ _ _ _ =>
    change _ ≤ _
    have ending := argumentParts_following text header
    rw [parts] at ending
    exact ending ▸ fixedAfter_result_bound text _ ";" false (by decide)

/-- First_Or_Default executes before the ordinary declaration dispatcher.
Carry its actual selected argument and stored bytes through every later
object, type, ordinary function, expression function, and local procedure. -/
theorem afterArgument {file : OriginalFile} {schema : StateSchema} (globals : Integer.Analysis) (bits : Boolean.Analysis)
    {library : PackageBindings.Metadata} {calls : MainDispatch.Calls} {header cursor : ParserState} {fallback : Source}
    {initial : Facts} {stores : Stores} {functions : Prefix} {procedures : ScalarProcedures.Environment} {final rows checks}
    (valid : file.Valid) (schemaValid : schema.Valid) (raw : Arguments.Runtime.Arguments)
    (earlier : functions.Valid schema) (previous : procedures.Valid)
    (stored : StoredPrefix file (mainContext schema globals bits false) header initial)
    (fit : initial.Fits (sourceMainInputs schema (some fallback) raw) stores)
    (argument : readArgument file.prefixBytes header = some (fallback, cursor)) (started : file.first ≤ cursor.position)
    (path : let p := mainProgram file schema globals bits (some fallback) library calls
      At p ⟨cursor, (argumentRow file header cursor).next p.context initial (), functions, procedures⟩ final rows checks) :
    let p := mainProgram file schema globals bits (some fallback) library calls
    let d := argumentRow file header cursor
    Ready p final ∧ ObjectElaboration file p.context initial (sourceMainInputs schema (some fallback) raw) stores
      ⟨final.parser, final.facts, d :: rows⟩ (appendChecks (some ((d.initializerChecks p.context initial).map .path)) checks) := by
  let p := mainProgram file schema globals bits (some fallback) library calls
  let d := argumentRow file header cursor
  have arg := argument_source_row (file := file) (ctx := p.context) rfl stored.texts.names argument
  have entry := sourceMainInputs_fit schemaValid globals bits (some fallback) raw
  have next := arg.storedPrefix stored.scalars stored.bits stored.arrays stored.texts.metadata stored.subtypes rfl rfl stored.reader.scalars
  obtain ⟨_, _, _, nextFit, _, _⟩ := Declaration.execute entry fit arg.form arg.admitted
  obtain ⟨ready, tail, locations⟩ := path.elaboration valid started (following_bound arg.source) ⟨next, earlier, previous⟩ entry nextFit
  have order : ∀ other ∈ rows, d.site.unit = other.site.unit ∧ d.site.span.after ≤ other.site.span.first := by
    intro other member
    obtain ⟨unit, following⟩ := locations other member
    exact ⟨unit.symm, following⟩
  have formed : Formed p.context initial (d :: rows) :=
    ⟨arg.form, order, fun a h => by cases Option.some.inj (arg.admitted.symm.trans h); exact tail.formed⟩
  have admitted : checkDeclarations p.context initial (d :: rows) = some final.facts := by
    change ((d.admit p.context initial).bind _) = _
    rw [arg.admitted]
    exact tail.admitted
  obtain ⟨later, emitted, safe⟩ := tail.obligations
  refine ⟨ready, ⟨tail.beginToken, formed, admitted, ready.objects, ?_, ordered_execution entry formed admitted fit⟩⟩
  refine ⟨(d.initializerChecks p.context initial).map .path ++ later, ?_, ?_⟩
  · rw [emitted]
    rfl
  · intro check member
    rcases List.mem_append.mp member with head | rest
    · obtain ⟨obligation, atValue, rfl⟩ := List.mem_map.mp head
      exact List.all_eq_true.mp (d.initializerChecks_discharge arg.form arg.admitted) obligation atValue
    · exact safe _ rest

/-- Enter Main with the actual process arguments, stored declaration values
and the callable environments produced by this original source traversal. -/
theorem enterMain {file schema globals bits option library calls initial final rows checks raw stores}
    (path : At (mainProgram file schema globals bits option library calls) initial final rows checks)
    (valid : file.Valid) (schemaValid : schema.Valid) (started : file.first ≤ initial.parser.position)
    (bounded : initial.parser.position ≤ file.prefixBytes.length + 1)
    (ready : Ready (mainProgram file schema globals bits option library calls) initial)
    (fit : initial.facts.Fits (sourceMainInputs schema option raw) stores) :
    let args := sourceMainInputs schema option raw
    Ready (mainProgram file schema globals bits option library calls) final ∧ MainDispatch.Discharged checks ∧
      ∃ reached, executeDeclarations args stores rows = some reached ∧
        (mainRuntime args reached).Fits (contextOf ⟨final.parser, false, false⟩) localLayout schema
          ((contextOf ⟨final.parser, false, false⟩).flow (bodyOf ⟨final.parser, false, false⟩).facts) := by
  obtain ⟨done, proof, _⟩ := path.elaboration valid started bounded ready (sourceMainInputs_fit schemaValid globals bits option raw) fit
  exact ⟨done, proof.obligations, proof.mainInvocation schemaValid⟩

end Silver.ScalarFunctions.Initializers.MainWalk
