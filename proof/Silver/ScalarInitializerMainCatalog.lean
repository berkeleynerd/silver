module

public import Silver.ScalarInitializerMainPhysicalScan
public import Silver.ScalarInitializerCatalogOperands
public import Silver.NoncallableDeclarationHistory

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainCatalog
open Occurrence Occurrence.Mixed Predicate Compose ExpressionFunctions MainWalk

/-- A reached Main catalogue compares the local declarations and the
completed package prefix, retaining the nominal array identities needed
when a later declaration appends a new array type. -/
structure At (text : Source) (library : PackageBindings.Metadata) (state : ParserState) (prior : Prefix) : Prop where
  locals : prior.Matches state
  metadata : FunctionBindings.ValidMetadata text state.functions
  known : CallableTypesKnown state
  slots : prior.PackageSlots library
  count : prior.routines.length = library.completed
  within : library.completed ≤ library.routines.length

theorem At.matched {p : MainWalk.Program} {s : MainWalk.Cursor}
    (known : At p.file.prefixBytes p.library s.parser s.functions) : CatalogOperands.Matched p.context (p.scope s) s.parser :=
  CatalogDeclarations.sameDeclarations (mainCatalog s.parser p.library) s.parser.arrayNames.types s.functions
    known.locals.firsts known.locals.signatures known.slots known.count known.within (Packages.initialState p.context.schema)

theorem entry (text : Source) {library : PackageBindings.Metadata} {state : ParserState} {prior : Prefix}
    (functions : state.functions = {}) (procedures : state.procedures = {}) (locals : prior.locals = [])
    (slots : prior.PackageSlots library) (count : prior.routines.length = library.completed)
    (within : library.completed ≤ library.routines.length) : At text library state prior := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, slots, count, within⟩
  · rw [locals, functions]; rfl
  · rw [locals, functions]; rfl
  · rw [functions]; exact ⟨by decide, by decide, (fun _ h => by cases h), fun _ h => by cases h⟩
  · rw [functions]; intro _ absent; cases absent
  · rw [procedures]; intro _ absent; cases absent

theorem At.noncallable {text library state next prior} (frame : At text library state prior)
    (fields : NoncallableTypeExtension state next) : At text library next prior := by
  obtain ⟨more, types⟩ := fields.typePrefix
  refine ⟨⟨?_, ?_⟩, ?_, fields.callableTypesKnown frame.known, frame.slots, frame.count, frame.within⟩
  · rw [fields.functions]; exact frame.locals.firsts
  · rw [fields.functions, types, catalogSignatures_typePrefix _ _ _ frame.metadata frame.known.functions]; exact frame.locals.signatures
  · rw [fields.functions]; exact frame.metadata

private theorem objectFields (file : OriginalFile) (s : ParserState) (caller : Caller) (value : StoredObject) :
    NoncallableTypeExtension s (value.control file s caller) := by
  cases value <;> exact ⟨rfl, rfl, [], (List.append_nil _).symm⟩

private theorem typeFields {text arguments state kind next} (read : readMainType text arguments state = some (kind, next)) :
    NoncallableTypeExtension state next := by
  dsimp only [readMainType] at read
  split at read
  · rename_i selected
    cases read
    have source := array_type_declaration_sound _ _ _ selected
    have shape := array_type_declaration_fields source
    refine ⟨?_, ?_, _, array_type_declaration_types source⟩ <;> rw [shape]
  · split at read
    · rename_i selected
      cases read
      have source := subtype_declaration_sound _ _ _ selected
      generalize selectedState : subtypeDeclarationAt text state arguments = after at source ⊢
      cases source; exact ⟨rfl, rfl, [], (List.append_nil _).symm⟩
    · contradiction

/-- Both native callable headers bind all pooled formal type identities in
array types already visible before that declaration. -/
private theorem functionTypes (text : Source) (s : ParserState) (args : Bool) (known : CallableTypesKnown s) :
    CallableTypesKnown (functionHeaderFrame text s args) := by
  have initial : CallableTypesKnown (functionHeaderInitial text s) := ⟨known.functions, known.procedures⟩
  have header := parametersModel_callable_types_known text _ args initial
  exact ⟨header.functions, header.procedures⟩

private theorem procedureTypes (text : Source) (s : ParserState) (args : Bool) (known : CallableTypesKnown s) :
    CallableTypesKnown (procedureHeaderFrame text s args) := by
  have initial : CallableTypesKnown (procedureHeaderInitial text s) := ⟨known.functions, known.procedures⟩
  have header := procedureParametersModel_callable_types_known text _ args initial
  exact ⟨header.functions, header.procedures⟩

private theorem procedure {text library state prior arguments calls} (frame : At text library state prior)
    (valid : Expressions.ValidState text state) (ok : (ProcedureBodyNative.declaration calls text state arguments).position ≠ 0) :
    At text library (ProcedureBodyNative.declaration calls text state arguments) prior := by
  have ready := (ProcedureBodyNative.declaration_header valid ok).1
  obtain ⟨_, _, _, _, entered⟩ := ProcedureBodyNative.declaration_stages ok
  have done := ProcedureBodyNative.accepted (entered ▸ ok)
  rw [entered, done.2.2.2.2]
  refine ⟨⟨frame.locals.firsts, frame.locals.signatures⟩, frame.metadata, ⟨frame.known.functions, ?_⟩, frame.slots, frame.count, frame.within⟩
  intro formal member
  have bound := (procedureTypes text state arguments frame.known).procedures formal member
  change formal.typeId ≤ state.arrayNames.types.length
  simpa only [ready.arrayTypes] using bound

private theorem installFunction {text library state prior arguments next} (frame : At text library state prior)
    (header : FunctionHeaderReady text state arguments) (body : Occurrence.Body)
    (first : body.firstFormal = (functionHeaderFrame text state arguments).firstParameter)
    (signature : body.signature = localSignature text state arguments)
    (installed : next.functions = FunctionBindings.append (functionHeaderFrame text state arguments).functions
      (functionSourceEntry (functionHeaderFrame text state arguments) (functionNameFirst text state) (functionNameAfter text state)
        (functionHeaderResult text state arguments)))
    (types : next.arrayNames.types = state.arrayNames.types) (procedures : next.procedures = state.procedures) :
    At text library next (prior.appendLocal body) := by
  let h := functionHeaderFrame text state arguments
  let item := functionSourceEntry h (functionNameFirst text state) (functionNameAfter text state) (functionHeaderResult text state arguments)
  have signatures : catalogSignatures h.functions state.arrayNames.types = catalogSignatures state.functions state.arrayNames.types :=
    (congrArg (catalogSignatures h.functions ·) header.arrayTypes.symm).trans header.catalogPrefix
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, frame.slots, frame.count, frame.within⟩
  · rw [installed]
    change (prior.locals ++ [body]).map Body.firstFormal = (h.functions.items ++ [item]).map FunctionBindings.Signature.formalFirst
    simp only [List.map_append, List.map_cons, List.map_nil, frame.locals.firsts, header.items, first, h, item, functionSourceEntry]
  · rw [installed, types]
    change (prior.locals ++ [body]).map Body.signature = catalogSignatures (FunctionBindings.append h.functions item) state.arrayNames.types
    simp only [List.map_append, List.map_cons, List.map_nil, frame.locals.signatures, catalogSignatures_append, signatures, signature]
    exact congrArg (fun v => catalogSignatures state.functions state.arrayNames.types ++ [v])
      (congrArg (fun a => signatureModel h.functions item a) header.arrayTypes)
  · rw [installed]; exact FunctionBindings.append_valid header.valid.functions header.room header.signature
  · intro formal member
    rw [installed] at member
    have bound := (functionTypes text state arguments frame.known).functions formal member
    rw [header.arrayTypes] at bound
    rw [types]; exact bound
  · rw [procedures, types]; exact frame.known.procedures

private theorem ordinaryBody {d : Ordinary.LocalFunction} {outer arguments prior lengths after}
    (source : Ordinary.LocalAt d outer arguments prior (functionHeaderFrame d.file.prefixBytes outer arguments) lengths after)
    (header : FunctionHeaderReady d.file.prefixBytes outer arguments) :
    (d.asBody prior).firstFormal = (functionHeaderFrame d.file.prefixBytes outer arguments).firstParameter ∧
      (d.asBody prior).signature = localSignature d.file.prefixBytes outer arguments := by
  let h := functionHeaderFrame d.file.prefixBytes outer arguments
  have locals := source.headerRead.bodyRanges (readStoredObjects_source source.declarations)
  have functions : d.locals.control.functions = h.functions := by rw [locals.fields]
  have first : d.locals.control.firstParameter = h.firstParameter := by rw [locals.fields]
  have types : d.locals.control.arrayNames.types = h.arrayNames.types := by rw [locals.fields]
  have inRange : h.firstParameter ≤ h.functions.parameters.length := header.signature.2.2.2.1
  have count : h.functions.parameters.length + 1 - h.firstParameter = h.functions.parameters.length - h.firstParameter + 1 := by omega
  refine ⟨first, ?_⟩
  change (⟨functionDomains d.locals.control, RoutineReturn.domain d.resultType⟩ : Signature) = _
  simp only [functionDomains, functions, first, types, count, source.resultRead]
  rfl

private theorem ordinary {library state prior arguments calls} {d : Ordinary.LocalFunction} {lengths after}
    (frame : At d.file.prefixBytes library state prior)
    (source : Ordinary.LocalAt d state arguments prior (functionHeaderFrame d.file.prefixBytes state arguments) lengths after)
    (observed : Ordinary.FunctionObservations d calls state arguments after)
    (ok : (FunctionBodyNative.declaration calls d.file.prefixBytes state arguments).position ≠ 0) :
    At d.file.prefixBytes library (FunctionBodyNative.declaration calls d.file.prefixBytes state arguments) (prior.appendLocal (d.asBody prior)) := by
  have header := (FunctionBodyNative.declaration_header source.outerValid ok).1
  obtain ⟨first, signature⟩ := ordinaryBody source header
  have out := (observed.installed source ok).2.2.2.2.2.2.2.2
  rw [out]
  apply installFunction frame header _ first signature
  · simp only [Ordinary.LocalFunction.installed, source.resultRead]; rfl
  · rfl
  · rfl

/-- Every successful source-ordered Main declaration preserves the relation
that supplies concrete scalar and text readers at the next cursor. -/
theorem step {p : MainWalk.Program} {s next row checks} (source : Step p s next row checks)
    (frame : At p.file.prefixBytes p.library s.parser s.functions) : At p.file.prefixBytes p.library next.parser next.functions := by
  cases source with
  | object r _ => exact frame.noncallable (objectFields p.file s.parser _ r.val)
  | typeDecl selected => exact frame.noncallable (typeFields (MainDispatch.choose_source selected))
  | @ordinary next d lengths after unit selected original observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    rw [← unit] at frame ok ⊢
    exact ordinary frame original observed ok
  | @procedure next d lengths after unit selected original observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    exact procedure frame (unit ▸ original.outerValid) ok
  | @expression body next original selected =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    have header := (FunctionBodyNative.declaration_header original.valid ok).1
    rw [original.installed]
    exact installFunction (next := finishLocal p.file.prefixBytes s.parser p.arguments body.after) frame header
      (MainDispatch.expressionBody p.file s.parser p.arguments s.functions body) rfl rfl rfl rfl rfl

end Silver.ScalarFunctions.Initializers.MainCatalog
