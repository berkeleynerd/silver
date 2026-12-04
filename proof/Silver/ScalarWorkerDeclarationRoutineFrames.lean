module

public import Silver.ScalarWorkerDeclarationRoutineInputs
public import Silver.ScalarWorkerBodyFrame
public import Silver.ScalarInitializerClosedBodyWorkers

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ExpressionFunctions

private theorem agreement {lib : PhysicalLibrary} {file : OriginalFile} {c : ParseContext} {cat facts}
    (closed : c.hasArguments = false)
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file (ClosedPhysical.nativeContext c) cat
      (CatalogDeclarations.lookup cat c.arrayTypes) facts)
    {p : Nat} (first : file.first ≤ p) (last : p ≤ file.prefixBytes.length + 1) :
    (routineFrame file c cat facts).Agreement lib := by
  apply OperandFrame.ofBody (routineFrame file c cat facts) frame rfl _ _ first last (Or.inl ⟨rfl, rfl⟩) True.intro
  · exact congrArg ParseContext.flow (ClosedPhysical.nativeContext_model c closed).symm
  · exact congrArg (initializerLengths file.prefixBytes) (ClosedPhysical.nativeContext_model c closed).symm

private theorem fromStatementFrame (lib : PhysicalLibrary) {file state count} (valid : file.Valid)
    (legal : Expressions.ValidText file.prefixBytes) (frame : ClosedPhysical.StatementFrame file state count)
    {cat : Visibility.Catalog} (library : cat.library = {})
    (locals : FunctionBindings.ValidMetadata file.prefixBytes cat.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes cat.subtypes)
    (formals : Visibility.FormalNamesTyped cat.formals) {facts : ActiveFlow}
    (flow : Predicate.Native.ValidFlow (ClosedPhysical.nativeContext (procedurePrefixContext state count)) facts) :
    let c := procedurePrefixContext state count
    (routineFrame file c cat facts).Agreement lib := by
  let c := procedurePrefixContext state count
  let native := ClosedPhysical.nativeContext c
  have closed : c.hasArguments = false := by
    change decide (state.dynamicFirst ≠ 0) = false
    simp [frame.noArgument]
  have sizes : ∀ name ∈ native.names, name.staticLength ≤ maxSourceLength := by
    change ∀ name ∈ state.names, _
    rw [frame.names]
    intro _ absent
    cases absent
  have family := Single.emptyBodyWorkerFamily lib (file := file) native cat library valid legal rfl sizes
    locals subtypes formals (bodies := CatalogDeclarations.lookup cat c.arrayTypes) (fun _ => rfl)
  exact agreement closed (family native.scalarNames facts (frame.native false).1 flow) frame.first frame.valid.1

private theorem initialFlow {file state count} (frame : ClosedPhysical.StatementFrame file state count) :
    Predicate.Native.ValidFlow (ClosedPhysical.nativeContext (procedurePrefixContext state count))
      (procedurePrefixFacts state count) := by
  simpa only [procedurePrefixFacts, procedurePrefixContext, contextOf, contextFor, bodyFor, Bool.or_false]
    using (frame.native false).2

/-- The expression-function opener skips locals. The bound formals therefore
come from the parsed header itself, even when the expression later rejects. -/
theorem expressionAtHeader (lib : PhysicalLibrary) {file : OriginalFile} {outer arguments} (valid : file.Valid)
    (legal : Expressions.ValidText file.prefixBytes) (header : FunctionHeaderReady file.prefixBytes outer arguments)
    (first : file.first ≤ (functionHeaderFrame file.prefixBytes outer arguments).position)
    (boundPos : let h := functionHeaderFrame file.prefixBytes outer arguments
      (parameterFrame file.prefixBytes h).position ≠ 0) :
    let h := functionHeaderFrame file.prefixBytes outer arguments
    let bound := parameterFrame file.prefixBytes h
    let c := procedurePrefixContext bound h.scalarNames.length
    let mark := functionHeaderResult file.prefixBytes outer arguments
    expression lib.toPhysicalWorkers file file.prefixBytes c bound.position mark (localCatalog h) =
      MainPhysical.expression file file.prefixBytes c bound.position mark (localCatalog h) := by
  let h := functionHeaderFrame file.prefixBytes outer arguments
  let bound := parameterFrame file.prefixBytes h
  let c := procedurePrefixContext bound h.scalarNames.length
  have params : ParameterFramesAt h h.firstParameter bound := parameterFrames_reading boundPos
  have base : ScalarMetadata.HeaderReady h.scalarNames := header.emptyIntegers ▸ ScalarMetadata.headerReady_empty
  have frame : ClosedPhysical.StatementFrame file bound h.scalarNames.length :=
    ⟨parameterFrameModel_valid _ header.valid header.firstPositive,
      parameterFrameModel_headerReady _ header.valid header.firstPositive base,
      parameterFrameModel_scalar_count boundPos,
      (congrArg ParserState.names params.fields).trans header.closed.noNames,
      (congrArg ParserState.dynamicFirst params.fields).trans header.closed.noArguments,
      (congrArg ParserState.position params.fields) ▸ first⟩
  have closed : c.hasArguments = false := by
    change decide (bound.dynamicFirst ≠ 0) = false
    simp [frame.noArgument]
  apply expression_eq _ _ closed _ (Or.inr ⟨frame.first, frame.valid.1⟩)
  exact fromStatementFrame lib valid legal frame rfl header.valid.functions header.valid.2.2.2.2.2.2.2.1
    (RoutineCatalogNative.function_formals_typed legal header.valid) (initialFlow frame)

/-- When Body_Tail returns zero, Function_Return rejects the missing return
token before evaluating an input. A positive result supplies its own post-body
flow and source bounds, even when the returned expression or end name fails. -/
theorem returnedAtTail (lib : PhysicalLibrary) {file state count} (valid : file.Valid)
    (legal : Expressions.ValidText file.prefixBytes) (frame : ClosedPhysical.StatementFrame file state count)
    (pure : state.pure = true) {cat : Visibility.Catalog} (role : cat.role = .closedLocal) (library : cat.library = {})
    (locals : FunctionBindings.ValidMetadata file.prefixBytes cat.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes cat.subtypes)
    (formals : Visibility.FormalNamesTyped cat.formals) (mark : FunctionTypeResult) :
    let c := procedurePrefixContext state count
    let out := ClosedPhysical.body file false file.prefixBytes c (bodyOf ⟨state, false, false⟩) .returnOnly cat {}
    returned lib.toPhysicalWorkers file file.prefixBytes c out mark cat =
      ClosedPhysical.returned file file.prefixBytes c out mark cat := by
  let c := procedurePrefixContext state count
  let code := CatalogDeclarations.lookup cat c.arrayTypes
  let out := ClosedPhysical.body file false file.prefixBytes c (bodyOf ⟨state, false, false⟩) .returnOnly cat {}
  change returned _ _ _ _ out _ _ = ClosedPhysical.returned _ _ _ out _ _
  by_cases zero : out.position = 0
  · have missing : fixedAfter file.prefixBytes out.position "return" true = 0 :=
      (congrArg (fun p => fixedAfter file.prefixBytes p "return" true) zero).trans rfl
    dsimp only [returned, ClosedPhysical.returned]
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    simp only [RoutineReturn.native, RoutineReturn.implementation,
      RoutineReturn.Tree.eval, missing, ite_true]
  · obtain ⟨after, instructions, seen, anchored, _, _, _, _, _, _, first, last, _, _⟩ :=
      ClosedPhysical.statements frame valid pure (catalog := cat) role library (ProcedureBindings.valid_empty _)
        (semantic := code) (fun _ => rfl) false .returnOnly false zero
    have closed : c.hasArguments = false := by
      change decide (state.dynamicFirst ≠ 0) = false
      simp [frame.noArgument]
    have observed := ClosedPhysical.workerBody frame lib valid legal role library locals subtypes formals
      (ProcedureBindings.valid_empty _) (static := code) (fun _ => rfl) false seen (seen ▸ zero) anchored
    rw [show out = after.scan from seen]
    exact returned_eq _ _ closed (agreement closed observed.2 first last) (Or.inr ⟨first, last⟩)

/-- The output reader keeps the original input frame for every written out
formal and only advances the parser carrying the output slots. -/
theorem outputsAtFrame (lib : PhysicalLibrary) {file state count} (valid : file.Valid)
    (legal : Expressions.ValidText file.prefixBytes) (frame : ClosedPhysical.StatementFrame file state count)
    (first : 0 < state.firstProcedureParameter)
    {cat : Visibility.Catalog} (library : cat.library = {})
    (locals : FunctionBindings.ValidMetadata file.prefixBytes cat.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes cat.subtypes)
    (formals : Visibility.FormalNamesTyped cat.formals) :
    outputs lib.toPhysicalWorkers file file.prefixBytes state count cat =
      ClosedPhysical.outputs file file.prefixBytes state count cat := by
  have closed : (procedurePrefixContext state count).hasArguments = false := by
    change decide (state.dynamicFirst ≠ 0) = false
    simp [frame.noArgument]
  exact outputs_eq closed (fromStatementFrame lib valid legal frame library locals subtypes formals (initialFlow frame))
    (Or.inr ⟨frame.first, frame.valid.1⟩) first

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
