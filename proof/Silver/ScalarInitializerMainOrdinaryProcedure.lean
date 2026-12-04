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
    (tailRead : p.procedure.bodyTail = ClosedPhysical.body p.file false)
    (wholeRead : p.procedure.readBody = ClosedPhysical.body p.file true)
    (accepted : (ProcedureBodyNative.declaration p.procedure p.file.prefixBytes s.parser p.arguments).position ≠ 0) :
    ∃ (d : Ordinary.LocalProcedure), ∃ lengths after, d.file = p.file ∧
      Ordinary.ProcedureAt d s.parser p.arguments s.functions s.procedures
        (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after ∧
      Ordinary.ProcedureObservations p.procedure d.file.prefixBytes s.parser p.arguments d.locals.control d.bound d.ready after.scan := by
  let text := p.file.prefixBytes
  let h := procedureHeaderFrame text s.parser p.arguments
  let cat := ProcedureBodyNative.closedCatalog h
  let raw := Ordinary.procedureReadings p.procedure text s.parser p.arguments
  let semantic := (Ordinary.closedPrefix s.functions).bodies emptyFrame
  have header := (ProcedureBodyNative.declaration_header outer accepted).1
  have parsed : ClosedHeaderAt text s.parser p.arguments true h := .procedure (ProcedureBodyNative.declaration_stages accepted).2.1
  obtain ⟨rows, read, sameLocals, first, bindings, output, readyPos, bodyPos⟩ :=
    ClosedPhysical.procedureFrame file outer started safe table.locals localRead accepted
  let input := Ordinary.procedureStart text raw.bound
  let count := rows.control.scalarNames.length
  let inputCtx := procedurePrefixContext input count
  let ctx := procedurePrefixContext raw.ready count
  let assigned := Ordinary.procedureInitialized text raw.bound raw.ready
  have source := readStoredObjects_source read
  have fields := (parsed.bodyRanges source).fields
  have inputFrame := ClosedPhysical.procedureStatementFrame header parsed first source bindings
  have inputTypes : input.arrayNames.types = h.arrayNames.types := by
    have installed := congrArg (fun q : ParserState => q.arrayNames.types) bindings.fields
    have localTypes := congrArg (fun q : ParserState => q.arrayNames.types) fields
    exact installed.trans localTypes
  have inputFormal : 0 < input.firstProcedureParameter := by
    have installed := congrArg ParserState.firstProcedureParameter bindings.fields
    have localFirst := congrArg ParserState.firstProcedureParameter fields
    have same : input.firstProcedureParameter = h.firstProcedureParameter := installed.trans localFirst
    exact same ▸ header.firstPositive
  have inputPure : input.pure = true := by
    have hp : h.pure = true := Ordinary.header_pure parsed
    have installed := congrArg ParserState.pure bindings.fields
    have localPure := congrArg ParserState.pure fields
    exact installed.trans (localPure.trans hp)
  have headerSame : SameDeclarations (CatalogDeclarations.lookup cat h.arrayNames.types) semantic := by
    rw [show semantic = s.functions.closed from Ordinary.closedPrefix_bodies ..]
    exact ClosedPhysical.closedMatched h true s.functions (ClosedPhysical.procedureHeader_matches table.locals header)
  have inputSame : SameDeclarations (CatalogDeclarations.lookup cat input.arrayNames.types) semantic := inputTypes ▸ headerSame
  change p.procedure.outputs text input count cat = raw.ready at output
  rw [outputRead] at output
  obtain ⟨outputs, outSource⟩ := ClosedPhysical.outputs_original (file := p.file) inputSame (output ▸ readyPos)
  rw [output] at outSource
  have frame := ClosedPhysical.outputFrame outSource inputFrame inputFormal
  have bodyTypes : raw.ready.arrayNames.types = h.arrayNames.types :=
    (congrArg (fun q : ParserState => q.arrayNames.types) outSource.fields).trans inputTypes
  have pure : raw.ready.pure = true := (congrArg ParserState.pure outSource.fields).trans inputPure
  have bodySame : SameDeclarations (CatalogDeclarations.lookup cat raw.ready.arrayNames.types) semantic := bodyTypes ▸ headerSame
  have uses : Ordinary.ProcedureObservations p.procedure text s.parser p.arguments rows.control raw.bound raw.ready raw.result :=
    Ordinary.ProcedureReadings.ext sameLocals rfl rfl rfl
  have selected := ClosedPhysical.procedureBody (file := p.file) uses tailRead wholeRead
  change ClosedPhysical.body p.file (!assigned) text ctx (bodyOf ⟨raw.ready, assigned, false⟩) .endOnly cat h.procedures = raw.result at selected
  obtain ⟨after, code, observed, anchored, original, silent, _, calls, readers, _, _, _, _, _⟩ :=
    ClosedPhysical.statements frame file pure (catalog := cat) rfl rfl header.valid.procedures bodySame assigned .endOnly (!assigned) (selected ▸ bodyPos)
  let scope : ControlNative.Ordinary.Scope := ⟨text, ctx, cat, h.procedures⟩
  have signatures : MainCatalog.ProcedureTable h s.procedures := earlier.trans header.catalogPrefix.symm
  have lookups : scope.tables.Matches (Ordinary.procedureEnvironment s.functions s.procedures) := by
    apply ControlNative.ProcedureTables.Matches.closed rfl
    intro i positive within
    change ScalarProcedures.lookup s.procedures.signatures i = some (ProcedureBindings.signatureModel h.procedures
      (ProcedureBindings.signature h.procedures i) raw.ready.arrayNames.types)
    rw [bodyTypes]
    exact signatures.lookup positive within
  have sameLengths : initializerLengths text ctx = initializerLengths text inputCtx :=
    ClosedPhysical.closedLengths text frame.names inputFrame.names
  change ControlBlocks.Composition p.file ctx cat semantic localLayout (initializerLengths text ctx)
    (applicationOf (Ordinary.procedureScan text raw.bound raw.ready)) code after at original
  change Statements.ReaderFacts p.file ctx cat semantic (initializerLengths text ctx) at readers
  rw [sameLengths] at original readers
  have inputs : (reachedSource p.file inputCtx cat NativeInput.ordinary.mask inputCtx.flow semantic
      (initializerLengths text inputCtx)).Valid inputCtx inputCtx.flow semantic := reachedDepth_valid (inputFrame.context file semantic) _
  have formals : procedureFormals rows.control = procedureFormals h := by
    unfold procedureFormals
    rw [fields]
  let d : Ordinary.LocalProcedure := ⟨p.file, rows, raw.bound, raw.ready, outputs, code⟩
  refine ⟨d, initializerLengths text inputCtx, after, rfl,
    ⟨file, parsed, header.valid, outer, first, header.firstPositive, read, bindings, inputFrame.valid, inputFrame.first, outSource,
      inputs, original, silent, lookups.block calls, readers, ?_, rfl, anchored⟩,
    Ordinary.ProcedureReadings.ext sameLocals rfl rfl (selected.symm.trans observed)⟩
  change ∀ formal ∈ procedureFormals rows.control, formal.mode = .input ∨ formal.domain.IsScalar
  rw [formals]
  exact ClosedPhysical.procedureModes table.known header

end Silver.ScalarFunctions.Initializers.MainPhysical
