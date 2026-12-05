module

public import Silver.ScalarInitializerClosedProcedureContext
public import Silver.ScalarInitializerMainReached

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainWalk ApplicationPackages

/-- Read the closed procedure at its actual declaration. Locals and output
assignments construct the exact starting frame for the selected statement
scanner. Calls in that scanner use the earlier procedures of the outer Main. -/
theorem ordinaryProcedure {p : MainWalk.Program} {s : MainWalk.Cursor} (file : p.file.Valid)
    (outer : Expressions.ValidState p.file.prefixBytes s.parser) (started : p.file.first ≤ s.parser.position)
    (safe : s.functions.Valid p.context.schema) (table : MainCatalog.At p.file.prefixBytes p.library s.parser s.functions)
    (earlier : MainCatalog.ProcedureTable s.parser s.procedures)
    (localRead : p.procedure.locals = ClosedPhysical.locals p.file)
    (outputRead : p.procedure.outputs = ClosedPhysical.outputs p.file)
    (tailRead : p.procedure.bodyTail = ClosedPhysical.procedureBodyScan p.file false)
    (wholeRead : p.procedure.readBody = ClosedPhysical.procedureBodyScan p.file true)
    (accepted : (ProcedureBodyNative.declaration p.procedure p.file.prefixBytes s.parser p.arguments).position ≠ 0) :
    ∃ (d : Ordinary.LocalProcedure), ∃ lengths after, d.file = p.file ∧
      Ordinary.ProcedureAt d s.parser p.arguments s.functions s.procedures
        (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after ∧
      Ordinary.ProcedureObservations p.procedure d.file.prefixBytes s.parser p.arguments d.locals.control d.bound d.ready after := by
  let text := p.file.prefixBytes
  let h := procedureHeaderFrame text s.parser p.arguments
  let cat := ProcedureBodyNative.closedCatalog h
  let semantic := (Ordinary.closedPrefix s.functions).bodies emptyFrame
  have header := (ProcedureBodyNative.declaration_header outer accepted).1
  have parsed : ClosedHeaderAt text s.parser p.arguments true h := .procedure (ProcedureBodyNative.declaration_stages accepted).2.1
  obtain ⟨rows, read, sameLocals, first, bindings, output, readyPos, bodyPos⟩ :=
    ClosedPhysical.procedureFrame file outer started safe table.locals localRead accepted
  generalize rawEq : Ordinary.procedureReadings p.procedure p.file.prefixBytes s.parser p.arguments = raw
    at sameLocals bindings output readyPos bodyPos
  let input := Ordinary.procedureStart text raw.bound
  let count := rows.control.scalarNames.length
  let inputCtx := procedurePrefixContext input count
  let ctx := ProcedureBodyNative.procedureContext raw.ready count
  let assigned := Ordinary.procedureInitialized text raw.bound raw.ready
  have source := readStoredObjects_source read
  have fields := (parsed.bodyRanges source).fields
  have inputFrame := ClosedPhysical.procedureStatementFrame header parsed first source bindings
  have inputTypes : input.arrayNames.types = h.arrayNames.types := by
    have installed := congrArg (fun q : ParserState => q.arrayNames.types) bindings.fields
    have localTypes := congrArg (fun q : ParserState => q.arrayNames.types) fields
    exact installed.trans localTypes
  have inputFormal : input.firstProcedureParameter = h.firstProcedureParameter := by
    have installed := congrArg ParserState.firstProcedureParameter bindings.fields
    have localFirst := congrArg ParserState.firstProcedureParameter fields
    exact installed.trans localFirst
  have headerSame : SameDeclarations (CatalogDeclarations.lookup cat h.arrayNames.types) semantic := by
    rw [show semantic = s.functions.closed from Ordinary.closedPrefix_bodies ..]
    exact ClosedPhysical.closedMatched h true s.functions (ClosedPhysical.procedureHeader_matches table.locals header)
  have inputSame : SameDeclarations (CatalogDeclarations.lookup cat input.arrayNames.types) semantic := inputTypes ▸ headerSame
  have initialized : ∃ outputs, OutputPrefix.SourceAt p.file input count cat semantic (initializerLengths text inputCtx)
      (OutputPrefix.formalWindow input) input outputs raw.ready := by
    change ProcedureBodyNative.prepareOutputs p.procedure text h input count cat = raw.ready at output
    by_cases bare : procedureFormalCount h = 0
    · have same : input = raw.ready := by simpa only [ProcedureBodyNative.prepareOutputs, bare, ↓reduceIte] using output
      refine ⟨[], ?_⟩
      rw [← same]
      exact OutputPrefix.SourceAt.bare (same ▸ readyPos) (inputFormal.trans ((procedureFormalCount_zero h).mp bare))
    · have called : ClosedPhysical.outputs p.file text input count cat = raw.ready := by
        simpa only [ProcedureBodyNative.prepareOutputs, ite_eq_right bare, outputRead] using output
      have positive : 0 < input.firstProcedureParameter := Nat.pos_of_ne_zero fun zero =>
        bare ((procedureFormalCount_zero h).mpr (inputFormal.symm.trans zero))
      obtain ⟨outputs, source⟩ := ClosedPhysical.outputs_original (file := p.file) inputSame (called ▸ readyPos) positive
      exact ⟨outputs, called ▸ source⟩
  obtain ⟨outputs, outSource⟩ := initialized
  have frame := ClosedPhysical.outputFrame outSource inputFrame
  have bodyTypes : raw.ready.arrayNames.types = h.arrayNames.types :=
    (congrArg (fun q : ParserState => q.arrayNames.types) outSource.fields).trans inputTypes
  have bodySame : SameDeclarations (CatalogDeclarations.lookup cat raw.ready.arrayNames.types) semantic := bodyTypes ▸ headerSame
  have uses : Ordinary.ProcedureObservations p.procedure text s.parser p.arguments rows.control raw.bound raw.ready raw.result :=
    rawEq.trans (Ordinary.ProcedureReadings.ext sameLocals rfl rfl rfl)
  have selected := ClosedPhysical.procedureBody (file := p.file) uses tailRead wholeRead
  change ClosedPhysical.procedureBodyScan p.file (!assigned) text ctx (bodyFor ⟨raw.ready, assigned, false⟩ true)
    .endOnly cat h.procedures = raw.result at selected
  obtain ⟨after, code, observed, anchored, original, _, calls, readers, _, _, _, _, _⟩ :=
    ClosedPhysical.procedure_statements frame file (catalog := cat) rfl rfl header.valid.procedures
      bodySame assigned .endOnly (!assigned) (selected ▸ bodyPos)
  let scope : ControlNative.Ordinary.Scope := ⟨text, ctx, cat, h.procedures⟩
  have previous : MainCatalog.ProcedureTable h s.procedures :=
    earlier.header outer header (ProcedureBodyNative.declaration_stages accepted).2.1
  have lookups : scope.tables.Matches (Ordinary.procedureEnvironment s.functions s.procedures) := by
    apply ControlNative.ProcedureTables.Matches.closed rfl
    intro i positive within
    change ∃ entry, s.procedures.entry i = some entry ∧
      entry.signature = ProcedureBindings.signatureModel h.procedures (ProcedureBindings.signature h.procedures i) raw.ready.arrayNames.types ∧
      entry.summary = ProcedureEffects.ofMetadata (ProcedureBindings.signature h.procedures i).effects
    rw [bodyTypes]
    exact previous.lookup positive within
  have sameLengths := ClosedPhysical.closedLengths text (a := ctx) (b := inputCtx) frame.names inputFrame.names
  have bodySource := (congrArg (fun lengths => ControlBlocks.Composition p.file ctx cat semantic localLayout lengths
    (applicationOf (Ordinary.procedureScan text raw.bound raw.ready)) code after) sameLengths).mp original
  have bodyReaders := (congrArg (fun lengths => Statements.ReaderFacts p.file ctx cat semantic lengths) sameLengths).mp readers
  have inputs : (reachedSource p.file inputCtx cat NativeInput.ordinary.mask inputCtx.flow semantic
      (initializerLengths text inputCtx)).Valid inputCtx inputCtx.flow semantic := reachedDepth_valid (inputFrame.context file semantic) _
  have formals : procedureFormals rows.control = procedureFormals h := by
    have procedures := congrArg ParserState.procedures fields
    have firstFormal := congrArg ParserState.firstProcedureParameter fields
    have types := congrArg (fun q : ParserState => q.arrayNames.types) fields
    change rows.control.procedures = h.procedures at procedures
    change rows.control.firstProcedureParameter = h.firstProcedureParameter at firstFormal
    change rows.control.arrayNames.types = h.arrayNames.types at types
    simp only [procedureFormals, procedureFormalStart, procedures, firstFormal, types]
  let d : Ordinary.LocalProcedure := ⟨p.file, rows, raw.bound, raw.ready, outputs, code⟩
  refine ⟨d, initializerLengths text inputCtx, after, rfl,
    ⟨file, parsed, header.valid, outer, first, read, bindings, inputFrame.valid, inputFrame.first, outSource,
      inputs, bodySource, lookups.block calls, bodyReaders, ?_, rfl, anchored⟩,
    rawEq.trans (Ordinary.ProcedureReadings.ext sameLocals rfl rfl (selected.symm.trans observed))⟩
  change ∀ formal ∈ procedureFormals rows.control, formal.mode = .input ∨ formal.domain.IsScalar
  rw [formals]
  exact ClosedPhysical.procedureModes table.known header

end Silver.ScalarFunctions.Initializers.MainPhysical
