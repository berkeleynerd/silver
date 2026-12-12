module

public import Silver.ProtectedOrdinaryOutputExecution

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinaryOutputs
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageBodies
open ApplicationPackageFormalStorage ApplicationPackageFrameLayout
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers

/-- Current output assignments select their actual scalar or protected-getter
operands. Every invocation evaluates those operands in the preappend store,
with the exact native read, callee and acquisition accumulators. -/
theorem output_invocation {file : OriginalFile} {length reader cells base h locals ready}
    {env : Statements.Environment} {schema : StateSchema}
    (valid : file.Valid)
    (entry : PackageBody.Frame file h
      (begun (PackageBody.ordinaryCalls file length reader cells base) file.prefixBytes locals))
    (completed : h.signature.info.completed ≤ h.signature.info.routines.length)
    (prefixValid : env.functions.Valid schema)
    (stored : env.functions.StoredReads h.signature.info)
    (known : SameDeclarations
      (CatalogDeclarations.lookup h.catalog (PackageBody.context
        (begun (PackageBody.ordinaryCalls file length reader cells base) file.prefixBytes locals)).arrayTypes)
      (env.functions.bodies (initialState schema)))
    (localRead : enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
      file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : Completion.installOutputs (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes h h.catalog
        (begun (PackageReaders.completionCalls file length reader cells base).ordinary file.prefixBytes locals) = some ready) :
    let s := begun (PackageBody.ordinaryCalls file length reader cells base) file.prefixBytes locals
    let ctx := PackageBody.context s
    let static := env.functions.bodies (initialState schema)
    let formals := chosen true h.signature.info (formalIndices h.item)
    ∃ rows evaluated,
      OutputsAt file h.signature.info h.catalog static (formalIndices h.item) s rows evaluated ∧
      Stored evaluated.frame ready.frame formals ∧
      (∀ row ∈ rows.map Row.original, PackageBody.CheckedOutput file ctx static row) ∧
      (∀ cell ∈ h.signature.info.effectCells locals.reads, cell ∈ h.signature.info.effectCells ready.reads) ∧
      (∀ cell ∈ (rows.map Row.original).flatMap
        (PackageBody.outputReads file.prefixBytes.length h.signature.info env.functions),
        cell ∈ h.signature.info.effectCells ready.reads) ∧
      ready.prefixCallees = PackageBody.outputPrefixCallees emptyRoutineSet (rows.map Row.original) ∧
      ready.prefixAcquires = prefixAcquires false rows ∧
      ready.frame.directCallees = locals.frame.directCallees ∧
      discharged (OutputPrefix.schemas s.frame 0 static (rows.map Row.original)) = true ∧
      ∀ state : Statements.Runtime, state.Fits ctx (layout file.prefixBytes.length h.signature.info ctx)
        schema (initialFlow ctx) → ∃ values,
        OutputPrefix.evaluate s.frame 0 (env.functions.bodies state.shared.globals)
          (state.state (layout file.prefixBytes.length h.signature.info ctx)) (rows.map Row.original) = some values ∧
        ArgumentsFit (formals.map Formal.domain) values := by
  let c := PackageBody.ordinaryCalls file length reader cells base
  let s := begun c file.prefixBytes locals
  let ctx := PackageBody.context s
  let static := env.functions.bodies (initialState schema)
  obtain ⟨rows, evaluated, source, installed, reads, _, callees, acquires, frameCallees⟩ :=
    installed_sequence known outputs
  have prefixes := (enteredLocals_source localRead).prefixes
  have prefixEmpty : s.prefixCallees = emptyRoutineSet := prefixes.1
  have prefixIdle : s.prefixAcquires = false := prefixes.2
  have outputCallees := callees.trans source.callees
  rw [prefixEmpty] at outputCallees
  have outputAcquires := acquires.trans source.acquires
  rw [prefixIdle] at outputAcquires
  have unchanged : ready.frame.directCallees = locals.frame.directCallees := frameCallees
  have reached := entry.statementFrame.context valid static false
  have readers : Statements.ReaderFacts file ctx h.catalog static (initializerLengths file.prefixBytes ctx) := by
    refine ⟨?_, reached.scalars.toBaseReady, entry.valid.booleans.1, rfl⟩
    unfold reachedSource
    exact reachedDepth_valid reached _
  have arrays : ctx.ArraysReady file.prefixBytes := entry.valid.arrays.1
  have checked := source.checked_frame valid entry completed known
  have role : h.catalog.role = .packageRoutine ∨ h.catalog.role = .protectedAction := by
    cases held : h.inAction <;> simp [PackageHeader.catalog]
  have cover := source.coverage rfl role stored entry.typed.2.2.2.2.1
  rw [← reads] at cover
  refine ⟨rows, evaluated, source, installed, checked, cover.1, cover.2,
    outputCallees, outputAcquires, unchanged, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro obligation member
    obtain ⟨row, selected, included⟩ := List.mem_flatMap.mp member
    exact List.all_eq_true.mp (checked row selected).discharged obligation included
  · intro state fits
    obtain ⟨_, values, ran, typed⟩ := source.execution valid entry.typed completed known
      entry.first entry.valid.1 readers arrays entry.closed.arrayNames
      (env.functions.bodies_declarations _ state.shared.globals)
      (fun _ _ hit _ => (Prefix.ready prefixValid).sound fits.globals hit _)
      (state := state.state (layout file.prefixBytes.length h.signature.info ctx))
      ⟨trivial, fits.strings, state.effects.contains .reject, fits.allowed⟩
    exact ⟨values, ran, source.domains ▸ typed⟩

end Silver.Packages.ProtectedObjects.OrdinaryOutputs
