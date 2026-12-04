module

public import Silver.ScalarInitializerMainCatalog
public import Silver.ScalarInitializerMainOperands

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Occurrence Occurrence.Mixed Predicate Compose MainWalk

/-- The remaining callable readers are invoked only at reached declarations
with their actual stored objects and completed catalogue. -/
abbrev RoutineReaders (p : MainWalk.Program)
    (atCursor : MainWalk.Cursor → Prop := fun s => MainCatalog.At p.file.prefixBytes p.library s.parser s.functions) :=
  ∀ s : MainWalk.Cursor, p.file.first ≤ s.parser.position → s.parser.position ≤ p.file.prefixBytes.length + 1 →
  Ready (PhysicalText.mainProgram p) s → atCursor s →
  Callables (PhysicalText.mainProgram p) s

/-- A successful physical declaration scanner recovers the original rows,
all declaration and callable checks, their ordered execution and the exact
callable catalogue and interval pool at Main's begin token. -/
theorem elaboration {p : MainWalk.Program} {args : Inputs} (valid : p.file.Valid) (entry : args.Fits p.context)
    (routines : RoutineReaders p) (fuel : Nat) {s : MainWalk.Cursor} {stores : Stores}
    (first : p.file.first ≤ s.parser.position) (bound : s.parser.position ≤ p.file.prefixBytes.length + 1)
    (ready : Ready (PhysicalText.mainProgram p) s) (fit : s.facts.Fits args stores)
    (catalog : MainCatalog.At p.file.prefixBytes p.library s.parser s.functions)
    (success : (scan (PhysicalText.objectReaders p.file) (PhysicalText.mainProgram p) fuel (Cursor.state s)).control.position ≠ 0) :
    ∃ final rows checks,
      Cursor.state final = scan (PhysicalText.objectReaders p.file) (PhysicalText.mainProgram p) fuel (Cursor.state s) ∧
      MainCatalog.At p.file.prefixBytes p.library final.parser final.functions ∧ Ready (PhysicalText.mainProgram p) final ∧
      ObjectElaboration p.file p.context s.facts args stores ⟨final.parser, final.facts, rows⟩ checks ∧
      ∀ d ∈ rows, d.site.unit = p.file.kind ∧ s.parser.position - (p.file.first - 1) ≤ d.site.span.first := by
  let invariant := fun k : MainWalk.Cursor => MainCatalog.At p.file.prefixBytes p.library k.parser k.functions
  have read (k : MainWalk.Cursor) (start : p.file.first ≤ k.parser.position) (last : k.parser.position ≤ p.file.prefixBytes.length + 1)
      (seed : Ready (PhysicalText.mainProgram p) k) (frame : invariant k) :
      OperandInputs (PhysicalText.objectReaders p.file) (PhysicalText.mainProgram p) k ∧ Callables (PhysicalText.mainProgram p) k :=
    ⟨PhysicalText.mainOperands valid seed.objects (MainCatalog.At.matched (p := p) (s := k) frame) start last,
      routines k start last seed frame⟩
  obtain ⟨final, rows, checks, path, physical, completed⟩ := recoverWith (p := PhysicalText.mainProgram p) (r := PhysicalText.objectReaders p.file) (invariant := invariant) valid entry read
    (fun step prior => MainCatalog.step (p := PhysicalText.mainProgram p) step prior) fuel first bound ready fit catalog success
  obtain ⟨done, result, locations⟩ := path.elaboration valid first bound ready entry fit
  exact ⟨final, rows, checks, physical, completed, done, result, locations⟩

/-- The scanner's own terminal state and process invocation determine the
executable Main frame, including every object created by the recovered rows. -/
theorem invocation {file schema globals bits option library calls raw} (valid : OriginalFile.Valid file)
    (schemaValid : schema.Valid) (routines : RoutineReaders (MainWalk.mainProgram file schema globals bits option library calls))
    (fuel : Nat) {s : MainWalk.Cursor} {stores : Stores} (first : file.first ≤ s.parser.position)
    (bound : s.parser.position ≤ file.prefixBytes.length + 1)
    (ready : Ready (PhysicalText.mainProgram (MainWalk.mainProgram file schema globals bits option library calls)) s)
    (fit : s.facts.Fits (sourceMainInputs schema option raw) stores) (catalog : MainCatalog.At file.prefixBytes library s.parser s.functions)
    (success : let p := PhysicalText.mainProgram (MainWalk.mainProgram file schema globals bits option library calls)
      (scan (PhysicalText.objectReaders file) p fuel (Cursor.state s)).control.position ≠ 0) :
    let p := PhysicalText.mainProgram (MainWalk.mainProgram file schema globals bits option library calls)
    let args := sourceMainInputs schema option raw
    ∃ final rows checks, Cursor.state final = scan (PhysicalText.objectReaders file) p fuel (Cursor.state s) ∧
      MainCatalog.At file.prefixBytes library final.parser final.functions ∧ Ready p final ∧ MainDispatch.Discharged checks ∧
      ∃ reached, executeDeclarations args stores rows = some reached ∧
        (mainRuntime args reached).Fits (contextOf ⟨final.parser, false, false⟩) localLayout schema
          ((contextOf ⟨final.parser, false, false⟩).flow (bodyOf ⟨final.parser, false, false⟩).facts) := by
  obtain ⟨final, rows, checks, physical, table, done, result, _⟩ := elaboration valid
    (sourceMainInputs_fit schemaValid globals bits option raw) routines fuel first bound ready fit catalog success
  exact ⟨final, rows, checks, physical, table, done, result.obligations, result.mainInvocation schemaValid⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
