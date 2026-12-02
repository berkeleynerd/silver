module

public import Silver.ScalarInitializerClosedStatements
public import Silver.ScalarInitializerMainExpressionDeclaration

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainWalk ApplicationPackages

/-- A positive ordinary function declaration constructs its source definition
from that invocation's written locals, ranked body and final return operand. -/
theorem ordinaryFunction {p : MainWalk.Program} {s : MainWalk.Cursor} (file : p.file.Valid)
    (outer : Expressions.ValidState p.file.prefixBytes s.parser) (started : p.file.first ≤ s.parser.position)
    (safe : s.functions.Valid p.context.schema) (table : s.functions.Matches s.parser)
    (localRead : p.function.locals = ClosedPhysical.locals p.file)
    (bodyRead : p.function.body = ClosedPhysical.body p.file false)
    (returnRead : p.function.returned = ClosedPhysical.returned p.file)
    (ordinary : fixedAfter p.file.prefixBytes (functionHeaderFrame p.file.prefixBytes s.parser p.arguments).position "(" false = 0)
    (accepted : (FunctionBodyNative.declaration p.function p.file.prefixBytes s.parser p.arguments).position ≠ 0) :
    ∃ (d : Ordinary.LocalFunction), ∃ lengths after, d.file = p.file ∧
      Ordinary.LocalAt d s.parser p.arguments s.functions (functionHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after ∧
      Ordinary.FunctionObservations d p.function s.parser p.arguments after := by
  let text := p.file.prefixBytes
  let h := functionHeaderFrame text s.parser p.arguments
  let mark := functionHeaderResult text s.parser p.arguments
  let cat := localCatalog h
  let semantic := (Ordinary.closedPrefix s.functions).bodies emptyFrame
  obtain ⟨header, _⟩ := FunctionBodyNative.declaration_header outer accepted
  obtain ⟨_, parameters, _⟩ := FunctionBodyNative.declaration_stages accepted
  have parsed : ClosedHeaderAt text s.parser p.arguments false h := .function parameters
  obtain ⟨rows, read, localEq, first, bindings, scanPos, retPos⟩ :=
    ClosedPhysical.functionFrame file outer started safe table localRead ordinary accepted
  let bound := parameterFrame text rows.control
  let entry := Ordinary.procedureStart text bound
  let c := procedurePrefixContext entry rows.control.scalarNames.length
  let scan := bodyOf ⟨entry, false, false⟩
  have source := readStoredObjects_source read
  have fields := (parsed.bodyRanges source).fields
  have frame := ClosedPhysical.functionStatementFrame header parsed first source bindings
  have types : entry.arrayNames.types = h.arrayNames.types := by
    have boundTypes := congrArg (fun q : ParserState => q.arrayNames.types) bindings.fields
    have localTypes := congrArg (fun q : ParserState => q.arrayNames.types) fields
    exact boundTypes.trans localTypes
  have pure : entry.pure = true := by
    have boundPure := congrArg ParserState.pure bindings.fields
    have localPure := congrArg ParserState.pure fields
    have headerPure : h.pure = true := Ordinary.header_pure parsed
    exact boundPure.trans (localPure.trans headerPure)
  have same : SameDeclarations (CatalogDeclarations.lookup cat entry.arrayNames.types) semantic := by
    rw [types, show semantic = s.functions.closed from Ordinary.closedPrefix_bodies ..]
    exact ClosedPhysical.closedMatched h false s.functions (ClosedPhysical.functionHeader_matches table header)
  change (p.function.body text c scan .returnOnly cat {}).position ≠ 0 at scanPos
  change (p.function.returned text c (p.function.body text c scan .returnOnly cat {}) mark cat).after ≠ 0 at retPos
  rw [bodyRead] at scanPos retPos
  obtain ⟨after, code, observed, anchored, original, silent, noProcedures, _, readers, arrays, start, last, compatible, within⟩ :=
    ClosedPhysical.statements frame file pure (catalog := cat) rfl rfl (ProcedureBindings.valid_empty text) same false .returnOnly false scanPos
  change ClosedPhysical.body p.file false text c scan .returnOnly cat {} = after.scan at observed
  rw [observed, returnRead] at retPos
  obtain ⟨input, value, returned⟩ := ClosedPhysical.returned_original (ctx := c) same after.scan mark retPos
  let d : Ordinary.LocalFunction := ⟨p.file, rows, bound, mark, ⟨code, input⟩⟩
  refine ⟨d, initializerLengths text c, after, rfl,
    ⟨file, parsed, header.valid, outer, first, header.firstPositive, rfl, read, bindings,
      ⟨original, value, start, last, compatible, within⟩, ⟨silent, noProcedures rfl⟩, readers, arrays, rfl, anchored⟩, ?_⟩
  refine ⟨ordinary, localEq, rfl, ?_, ?_⟩
  · rw [bodyRead]
    exact observed
  · rw [returnRead]
    exact returned

end Silver.ScalarFunctions.Initializers.MainPhysical
