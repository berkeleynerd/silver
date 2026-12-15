module

public import Silver.ScalarControlPackageInvocation
public import Silver.ScalarControlPackageOutputExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackageBodies
open ApplicationPackageRoutineSources ApplicationPackageDeclarations ApplicationPackageObjectRows ApplicationPackageFrameLayout ApplicationPackageFormalStorage
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers

theorem OutputsAt.domains {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    rows.map (OutputPrefix.Row.domain s.frame 0) = (chosen true info indices).map Formal.domain := by
  let domain := fun (f : ProcedureBindings.Formal) => formalType (procedurePrefixFormal f) (context s).arrayTypes
  change rows.map (domain ∘ OutputPrefix.Row.formal) = _
  rw [← List.map_map, source.formals, List.map_map]
  rfl

/-- The begin token changes only the cursor. The reader domain for each
output RHS comes from the same physical entry that checked the locals. -/
theorem output_entry {file : OriginalFile} {specText constants info globals length reader cells base locals}
    (size : ValidText file.prefixBytes) (history : RoutineFrameFacts specText constants file.prefixBytes globals info)
    (started : file.first ≤ globals.position)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals) :
    let c := ordinaryCalls file length reader cells base
    Frame file (packageHeader file.prefixBytes globals info) (begun c file.prefixBytes locals) := by
  let h := packageHeader file.prefixBytes globals info
  let c := ordinaryCalls file length reader cells base
  let s := begun c file.prefixBytes locals
  obtain ⟨fields, first, before, opening⟩ := local_fields size history started signed present decls
  have cursor := fixed_window (by decide) opening
  have current : ReaderFrame file.prefixBytes s.frame := fields.reader.at_position cursor.2
  have metadata := readSignature_completion_typed size globals history.framed info history.typed
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  exact ⟨current.native.base, current.native.ready, ⟨⟨fields.closed.dynamicFirst, fields.closed.names, fields.closed.arrayNames⟩, fields.closed.pure⟩, Nat.le_trans first (Nat.le_of_lt cursor.1),
    fields.fields, fun item member => Nat.lt_trans (before item member) cursor.1,
    OrdinaryState.StateNames.of_declarations (states ▸ history.declarations), metadata, states ▸ history.bounds⟩

/-- The physical out RHSs are checked once, even in an uncalled routine.
At each invocation they all evaluate in the preappend store, using the
implementations of earlier calls at the current private state. -/
theorem invocation_outputs {file : OriginalFile} {length reader cells base globals info locals ready}
    {specText constants} (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText constants file.prefixBytes globals info)
    {env : Statements.Environment} (prior : PrefixFacts info env.functions env.library) (noLocals : env.functions.locals = [])
    (started : file.first ≤ globals.position) (room : info.completed < info.routines.length)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : let h := packageHeader file.prefixBytes globals info; let c := ordinaryCalls file length reader cells base
      installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some ready) :
    let h := packageHeader file.prefixBytes globals info
    let s := begun (ordinaryCalls file length reader cells base) file.prefixBytes locals
    let ctx := context s
    let static := env.functions.bodies (initialState info.stateSchema)
    let formals := chosen true h.signature.info (formalIndices h.item)
    ∃ rows evaluated, OutputsAt file h.signature.info h.catalog static (formalIndices h.item) s rows evaluated ∧
      Stored evaluated.frame ready.frame formals ∧ (∀ row ∈ rows, CheckedOutput file ctx static row) ∧
      (∀ cell ∈ h.signature.info.effectCells locals.reads, cell ∈ h.signature.info.effectCells ready.reads) ∧
      (∀ cell ∈ rows.flatMap (outputReads file.prefixBytes.length h.signature.info env.functions),
        cell ∈ h.signature.info.effectCells ready.reads) ∧
      ready.prefixCallees = outputPrefixCallees emptyRoutineSet rows ∧
      ready.frame.directCallees = locals.frame.directCallees ∧
      discharged (OutputPrefix.schemas s.frame 0 static rows) = true ∧
      ∀ state : Statements.Runtime, state.Fits ctx (layout file.prefixBytes.length h.signature.info ctx)
        info.stateSchema (initialFlow ctx) → ∃ values,
        OutputPrefix.evaluate s.frame 0 (env.functions.bodies state.shared.globals)
          (state.state (layout file.prefixBytes.length h.signature.info ctx)) rows = some values ∧
        ArgumentsFit (formals.map Formal.domain) values := by
  let h := packageHeader file.prefixBytes globals info
  let s := begun (ordinaryCalls file length reader cells base) file.prefixBytes locals
  let ctx := context s
  let static := env.functions.bodies (initialState info.stateSchema)
  have entry := output_entry size history started signed present decls
  obtain ⟨same, stored, _⟩ := header_tables (file := file) (globals := globals) prior noLocals room s
  obtain ⟨rows, evaluated, source, installed, reads, _, callees, _⟩ := installed_sequence same outputs
  have prefixEmpty : s.prefixCallees = emptyRoutineSet := (enteredLocals_source decls).prefixes.1
  have outputCallees := callees.trans source.callees
  rw [prefixEmpty] at outputCallees
  have frameCallees : ready.frame.directCallees = locals.frame.directCallees := by
    simpa only [s, begun] using installOutputs_frame_callees (before := s) rfl outputs
  have reached := entry.statementFrame.context valid static false
  have readers : Statements.ReaderFacts file ctx h.catalog static (initializerLengths file.prefixBytes ctx) := by
    refine ⟨?_, reached.scalars.toBaseReady, entry.valid.booleans.1, rfl⟩
    unfold reachedSource
    exact reachedDepth_valid reached _
  have arrays : ctx.ArraysReady file.prefixBytes := entry.valid.arrays.1
  have checked := source.checked entry.first entry.valid.1 readers arrays entry.closed.arrayNames
  have cover := source.coverage rfl
    (by cases held : h.inAction <;> simp [PackageHeader.catalog]) stored entry.typed.2.2.2.2.1
  rw [← reads] at cover
  refine ⟨rows, evaluated, source, installed, checked, cover.1, cover.2, outputCallees, frameCallees, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro obligation member
    obtain ⟨row, selected, included⟩ := List.mem_flatMap.mp member
    exact List.all_eq_true.mp (checked row selected).discharged obligation included
  · intro state fits
    obtain ⟨_, values, ran, typed⟩ := source.execution entry.first entry.valid.1 readers arrays entry.closed.arrayNames
      (env.functions.bodies_declarations _ state.shared.globals)
      (fun _ _ hit _ => (Prefix.ready prior.valid).sound fits.globals hit _)
      (state := state.state (layout file.prefixBytes.length h.signature.info ctx))
      ⟨trivial, fits.strings, state.effects.contains .reject, fits.allowed⟩
    exact ⟨values, ran, source.domains ▸ typed⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
