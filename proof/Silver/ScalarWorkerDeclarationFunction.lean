module

public import Silver.ScalarWorkerDeclarationRoutineFrames
public import Silver.ScalarWorkerClosedScanner

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ExpressionFunctions MainWalk ConditionNative.Reached

private theorem ordinaryResult_eq (native original : FunctionBodyNative.Calls) (s : FunctionBodyNative.Frame)
    (reads : let start := bodyOf ⟨Ordinary.procedureStart s.text s.bound, false, false⟩
      let result := original.body s.text s.context start .returnOnly s.catalog {}
      native.body s.text s.context start .returnOnly s.catalog {} = result ∧
        native.returned s.text s.context result s.resultType s.catalog =
          original.returned s.text s.context result s.resultType s.catalog) :
    FunctionBodyNative.ordinaryResult native s = FunctionBodyNative.ordinaryResult original s := by
  let start := bodyOf ⟨Ordinary.procedureStart s.text s.bound, false, false⟩
  let scan (calls : FunctionBodyNative.Calls) := calls.body s.text s.context start .returnOnly s.catalog {}
  let make (out : BodyScan) (v : NativeInput.Result) : FunctionBodyNative.OrdinaryResult :=
    let first := skipAt s.text (fixedAfter s.text (fixedAfter s.text v.after ";" false) "end" true)
    ⟨out, v, first, nameAfter s.text first⟩
  change make (scan native) (native.returned s.text s.context (scan native) s.resultType s.catalog) =
    make (scan original) (original.returned s.text s.context (scan original) s.resultType s.catalog)
  have value : native.returned s.text s.context (scan original) s.resultType s.catalog =
      original.returned s.text s.context (scan original) s.resultType s.catalog := reads.2
  rw [show scan native = scan original from reads.1, value]

private theorem forms_eq (native original : FunctionBodyNative.Calls) (s : FunctionBodyNative.Frame)
    (expression : s.expressionForm = true →
      native.expression s.text s.context s.bound.position s.resultType s.catalog =
        original.expression s.text s.context s.bound.position s.resultType s.catalog)
    (ordinary : s.expressionForm = false → FunctionBodyNative.ordinaryResult native s = FunctionBodyNative.ordinaryResult original s) :
    let forms := FunctionBodyNative.Tree.forms (.guard .following .invalid .installed)
    forms.eval native s = forms.eval original s := by
  dsimp only
  cases shape : s.expressionForm with
  | false => simp [FunctionBodyNative.Tree.eval, shape, ordinary shape]
  | true => simp [FunctionBodyNative.Tree.eval, shape, expression shape]

private theorem functionRun (native original : FunctionBodyNative.Calls) (text : Source)
    (outer header : ParserState) (first after : Nat) (mark : FunctionTypeResult) (arguments : Bool)
    (locals : fixedAfter text header.position "(" false = 0 →
      native.locals text header arguments (localCatalog header) = original.locals text header arguments (localCatalog header))
    (expression : fixedAfter text header.position "(" false ≠ 0 →
      let bound := parameterFrame text header
      bound.position ≠ 0 →
      let ctx := procedurePrefixContext bound header.scalarNames.length
      native.expression text ctx bound.position mark (localCatalog header) =
        original.expression text ctx bound.position mark (localCatalog header))
    (ordinary : fixedAfter text header.position "(" false = 0 →
      let cat := localCatalog header
      let rows := original.locals text header arguments cat
      let bound := parameterFrame text rows
      rows.position ≠ 0 → bound.position ≠ 0 →
      let ctx := procedurePrefixContext bound rows.scalarNames.length
      let start := bodyOf ⟨Ordinary.procedureStart text bound, false, false⟩
      let result := original.body text ctx start .returnOnly cat {}
      native.body text ctx start .returnOnly cat {} = result ∧
        native.returned text ctx result mark cat = original.returned text ctx result mark cat) :
    FunctionBodyNative.run native text outer header first after mark arguments =
      FunctionBodyNative.run original text outer header first after mark arguments := by
  let init (calls : FunctionBodyNative.Calls) := FunctionBodyNative.Frame.initial calls text outer header first after mark arguments
  let enter (s : FunctionBodyNative.Frame) : FunctionBodyNative.Frame :=
    let bound := parameterFrame s.text s.locals
    {s with bound, context := procedurePrefixContext bound s.locals.scalarNames.length}
  let forms := FunctionBodyNative.Tree.forms (.guard .following .invalid .installed)
  have equation (calls : FunctionBodyNative.Calls) : FunctionBodyNative.run calls text outer header first after mark arguments =
      if decide ((init calls).locals.position = 0) then invalidState else
      if decide ((enter (init calls)).bound.position = 0) then invalidState else forms.eval calls (enter (init calls)) := rfl
  have same : init native = init original := by
    by_cases shape : fixedAfter text header.position "(" false = 0
    · simp [init, FunctionBodyNative.Frame.initial, shape, locals shape]
    · simp [init, FunctionBodyNative.Frame.initial, shape]
  rw [equation native, equation original, same]
  let s := init original
  let entered := enter s
  change (if decide (s.locals.position = 0) then invalidState else
      if decide (entered.bound.position = 0) then invalidState else forms.eval native entered) =
    (if decide (s.locals.position = 0) then invalidState else
      if decide (entered.bound.position = 0) then invalidState else forms.eval original entered)
  simp only [decide_eq_true_eq]
  by_cases localsStopped : s.locals.position = 0
  · simp only [ite_eq_left localsStopped]
  rw [ite_eq_right localsStopped, ite_eq_right localsStopped]
  by_cases boundStopped : entered.bound.position = 0
  · simp only [ite_eq_left boundStopped]
  rw [ite_eq_right boundStopped, ite_eq_right boundStopped]
  apply forms_eq native original entered
  · intro form
    have flag : decide (fixedAfter text header.position "(" false ≠ 0) = true := form
    have rows : s.locals = header := ite_eq_left flag
    have live : (parameterFrame text header).position ≠ 0 := by
      rw [← rows]
      exact boundStopped
    change native.expression text (procedurePrefixContext (parameterFrame text s.locals) s.locals.scalarNames.length)
      (parameterFrame text s.locals).position mark (localCatalog header) =
      original.expression text (procedurePrefixContext (parameterFrame text s.locals) s.locals.scalarNames.length)
        (parameterFrame text s.locals).position mark (localCatalog header)
    rw [rows]
    exact expression (of_decide_eq_true flag) live
  · intro form
    have flag : decide (fixedAfter text header.position "(" false ≠ 0) = false := form
    have regular : fixedAfter text header.position "(" false = 0 := Classical.not_not.mp (of_decide_eq_false flag)
    let rows := original.locals text header arguments (localCatalog header)
    have sameRows : s.locals = rows := ite_eq_right (Bool.eq_false_iff.mp flag)
    have rowsLive : rows.position ≠ 0 := by rw [← sameRows]; exact localsStopped
    have boundLive : (parameterFrame text rows).position ≠ 0 := by rw [← sameRows]; exact boundStopped
    apply ordinaryResult_eq native original entered
    change (let bound := parameterFrame text s.locals
      let ctx := procedurePrefixContext bound s.locals.scalarNames.length
      let start := bodyOf ⟨Ordinary.procedureStart text bound, false, false⟩
      let result := original.body text ctx start .returnOnly (localCatalog header) {}
      native.body text ctx start .returnOnly (localCatalog header) {} = result ∧
        native.returned text ctx result mark (localCatalog header) = original.returned text ctx result mark (localCatalog header))
    rw [sameRows]
    exact ordinary regular rowsLive boundLive

attribute [local irreducible] FunctionBodyNative.run ClosedPhysical.locals ClosedPhysical.body

/-- The outer declaration reaches its body only after parsing the name,
parameters, result type and is-token. Within the body, failure of any stage
returns the original invalid state. No final acceptance supplies the callbacks. -/
theorem functionAtCursor (lib : PhysicalLibrary) {file : OriginalFile} {outer : ParserState} (arguments : Bool)
    (valid : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (parser : Expressions.ValidState file.prefixBytes outer) (first : file.first ≤ outer.position)
    (prior : Prefix) {schema : Packages.StateSchema} (safe : prior.Valid schema) (matched : prior.Matches outer) :
    FunctionBodyNative.declaration (functions lib.toPhysicalWorkers (closedBody lib.toPhysicalWorkers) file)
        file.prefixBytes outer arguments =
      FunctionBodyNative.declaration (functionCalls file) file.prefixBytes outer arguments := by
  let t := file.prefixBytes
  let h := functionHeaderFrame t outer arguments
  let mark := functionHeaderResult t outer arguments
  let cat := localCatalog h
  rw [FunctionBodyNative.declaration_at, FunctionBodyNative.declaration_at]
  by_cases rejected : functionHeaderRejected t outer arguments
  · exact (ite_eq_left rejected).trans (ite_eq_left rejected).symm
  rw [ite_eq_right rejected, ite_eq_right rejected]
  by_cases noParameters : (functionHeaderParameters t outer arguments).position = 0
  · exact (ite_eq_left noParameters).trans (ite_eq_left noParameters).symm
  rw [ite_eq_right noParameters, ite_eq_right noParameters]
  by_cases stopped : mark.after = 0 ∨ h.position = 0
  · exact (ite_eq_left stopped).trans (ite_eq_left stopped).symm
  rw [ite_eq_right stopped, ite_eq_right stopped]
  have resultPos : mark.after ≠ 0 := fun z => stopped (Or.inl z)
  have bodyPos : h.position ≠ 0 := fun z => stopped (Or.inr z)
  have header := functionHeader_ready_of_parts parser rejected noParameters resultPos
  have parsed : ClosedHeaderAt t outer arguments false h := .function noParameters
  have within : file.first ≤ h.position :=
    Nat.le_trans first (Nat.le_of_lt (localHeader_advances_of_parts parser rejected noParameters resultPos bodyPos))
  have installed := ClosedPhysical.functionHeader_matches matched header
  apply functionRun
  · intro _
    exact closedLocals_eq lib parsed valid legal parser header.valid within prior safe installed
  · intro _
    exact expressionAtHeader lib valid legal header within
  · intro _
    dsimp only
    intro rowsPos boundPos
    obtain ⟨rows, scanned, same, _⟩ :=
      ClosedPhysical.locals_original parsed valid parser within prior safe installed rowsPos
    change (parameterFrame t (ClosedPhysical.locals file t h arguments cat)).position ≠ 0 at boundPos
    change (ClosedPhysical.locals file t h arguments cat) = rows.control at same
    rw [same] at boundPos
    let bound := parameterFrame t rows.control
    let start := Ordinary.procedureStart t bound
    have bindings : ParameterFramesAt rows.control rows.control.firstParameter bound := parameterFrames_reading boundPos
    have source := readStoredObjects_source scanned
    have frame := ClosedPhysical.functionStatementFrame header parsed within source bindings
    have kept := (parsed.bodyRanges source).fields
    have boundPure := congrArg ParserState.pure bindings.fields
    have localPure := congrArg ParserState.pure kept
    have headerPure : h.pure = true := Ordinary.header_pure parsed
    have pure : start.pure = true := boundPure.trans (localPure.trans headerPure)
    have bodyEqual := closed_body frame lib valid legal (cat := cat) rfl rfl header.valid.functions
      header.valid.2.2.2.2.2.2.2.1 (RoutineCatalogNative.function_formals_typed legal header.valid)
      (ProcedureBindings.valid_empty _) false false .returnOnly
    have returnEqual := returnedAtTail lib valid legal frame pure (cat := cat) rfl rfl header.valid.functions
      header.valid.2.2.2.2.2.2.2.1 (RoutineCatalogNative.function_formals_typed legal header.valid) mark
    dsimp only [functions, functionCalls]
    rw [same]
    exact ⟨bodyEqual, returnEqual⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
