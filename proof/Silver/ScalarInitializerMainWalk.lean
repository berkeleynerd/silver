module

public import Silver.ScalarInitializerMainRoutineSteps
public import Silver.ScalarCallProcedureObservations
public import Silver.ScalarCallLocalFunctionNative
public import Silver.ScalarExpressionFunctionPackageReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainWalk
open Occurrence Occurrence.Mixed Predicate Compose ExpressionFunctions ApplicationPackages

structure Program where
  file : OriginalFile
  arguments : Bool
  context : EntryContext
  library : PackageBindings.Metadata
  nativeAt : ArrayBindings.InitializerCells.Storage → MainDispatch.Calls

def Program.native (p : Program) : MainDispatch.Calls := p.nativeAt emptyFacts.cells

def Program.function (p : Program) : FunctionBodyNative.Calls := p.native.function
def Program.procedure (p : Program) : ProcedureBodyNative.Calls := p.native.procedure

structure Cursor where
  parser : ParserState
  facts : Facts
  functions : Prefix
  procedures : ScalarProcedures.LocalTable

/-- Main selects these alternatives by running the original declarations on
the physical array interval store of this cursor. Each zero result retains
the native lexical and operand-budget rejection before source decoding. -/
def Program.textAccepted (p : Program) (s : Cursor) : TextKind → Bool :=
  let calls := p.nativeAt s.facts.cells
  let catalog := Occurrence.mainCatalog s.parser p.library
  fun kind =>
    let call := match kind with | .character => calls.character | .string => calls.string
    decide ((call p.file.prefixBytes s.parser p.arguments catalog).position ≠ 0)

def Program.scope (p : Program) (s : Cursor) : Scope :=
  MainDispatch.objectScope s.parser p.library s.functions

abbrev Program.Object (p : Program) (s : Cursor) := MainDispatch.ObjectAt p.file p.arguments s.parser s.facts
  p.context (p.scope s) (storedReaders p.file p.context (p.scope s) s.parser s.facts)

noncomputable def Program.choose (p : Program) (s : Cursor) :
    Option (MainDispatch.Choice (p.Object s)) :=
  MainDispatch.read p.file p.arguments s.parser s.facts p.context p.library s.functions p.function p.procedure (p.textAccepted s)

/-- Native object helpers are linked on this exact reached frame, including
the rejected helpers that preceded a successful object. -/
def Program.ObjectResults (p : Program) (s : Cursor) : Prop :=
  let scope := p.scope s
  let readers := storedReaders p.file p.context scope s.parser s.facts
  MainDispatch.ObjectResults p.native p.file.prefixBytes s.parser p.arguments p.library
    (fun r : p.Object s => r.val.control p.file s.parser (scope.caller p.context s.facts))
    (MainDispatch.ObjectKind.guarded (p.textAccepted s) (MainDispatch.ObjectKind.read p.file p.arguments s.parser s.facts p.context scope readers))

def Program.afterObject (p : Program) (s : Cursor) (object : p.Object s) : Cursor :=
  {s with
    parser := object.val.control p.file s.parser ((p.scope s).caller p.context s.facts)
    facts := object.val.after p.file s.parser (p.scope s) p.context s.facts}

noncomputable def localReaders (file : OriginalFile) (prior : Prefix) (c : ParseContext)
    (catalog : Visibility.Catalog) : ExpressionFunctions.Readers file.prefixBytes :=
  let raw := reachedSource file c catalog NativeInput.ordinary.mask c.flow prior.closed (initializerLengths file.prefixBytes c)
  PackageShape.reachedDeclaration raw .allElements (ActiveFlow.initial c.scalarNames (Predicate.initialFacts c.hasArguments))

def ExpressionContext (p : Program) (s : Cursor) : ParseContext :=
  let h := functionHeaderFrame p.file.prefixBytes s.parser p.arguments
  boundContext h (parameterFrame p.file.prefixBytes h)

/-- All fields here name the same first source operand and its complete
native result. A parenthesized body closes over precisely the earlier locals. -/
structure ExpressionAt (p : Program) (s : Cursor) (body : CheckedBody) : Prop where
  valid : Expressions.ValidState p.file.prefixBytes s.parser
  original : let h := functionHeaderFrame p.file.prefixBytes s.parser p.arguments
    (localReaders p.file s.functions (ExpressionContext p s) (localCatalog h)).Original (callerAt (ExpressionContext p s))
  read : readLocal p.file (localReaders p.file s.functions) s.parser p.arguments s.functions.closed = some body
  native : let h := functionHeaderFrame p.file.prefixBytes s.parser p.arguments
    let bound := parameterFrame p.file.prefixBytes h
    let c := ExpressionContext p s
    p.function.expression p.file.prefixBytes c bound.position (functionHeaderResult p.file.prefixBytes s.parser p.arguments)
      (localCatalog h) = ⟨body.after, (NativeInput.parsedResult ⟨c, localCatalog h, none⟩ body.result.originalInput).reads⟩

private theorem expressionGuards {file : OriginalFile} {grammars outer arguments earlier body}
    (accepted : readLocal file grammars outer arguments earlier = some body) :
    localHeaderChecks file.prefixBytes outer arguments ∧
      fixedAfter file.prefixBytes (functionHeaderFrame file.prefixBytes outer arguments).position "(" false ≠ 0 ∧
      outer.position < body.after := by
  dsimp only [readLocal] at accepted
  split at accepted
  · rename_i header
    obtain ⟨result, resultRead, next⟩ := Option.bind_eq_some_iff.mp accepted
    split at next
    · rename_i progress
      cases next
      have samePosition : (parameterFrame file.prefixBytes (functionHeaderFrame file.prefixBytes outer arguments)).position =
          (functionHeaderFrame file.prefixBytes outer arguments).position := by
        let frame := functionHeaderFrame file.prefixBytes outer arguments
        have read : ParameterFramesAt frame frame.firstParameter (parameterFrame file.prefixBytes frame) :=
          parameterFrames_reading header.2.2.2.2
        have fields := read.fields
        unfold ParameterFrameFieldsPreserved at fields
        have position := congrArg ParserState.position fields
        exact position
      refine ⟨header, ?_, progress⟩
      rw [← samePosition]
      dsimp only [ExpressionFunctions.readBody] at resultRead
      split at resultRead
      · contradiction
      · assumption
    · contradiction
  · contradiction

theorem ExpressionAt.opened {p s body} (source : ExpressionAt p s body) :
    fixedAfter p.file.prefixBytes (functionHeaderFrame p.file.prefixBytes s.parser p.arguments).position "(" false ≠ 0 :=
  (expressionGuards source.read).2.1

private theorem expressionRun (calls : FunctionBodyNative.Calls) (text : Source)
    (outer frame : ParserState) (first after : Nat) (mark : FunctionTypeResult) (arguments : Bool) (following : Nat)
    (opened : fixedAfter text frame.position "(" false ≠ 0) (locals : frame.position ≠ 0)
    (bound : (parameterFrame text frame).position ≠ 0)
    (observed : (calls.expression text (boundContext frame (parameterFrame text frame))
      (parameterFrame text frame).position mark (localCatalog frame)).after = following)
    (advances : outer.position < following) :
    FunctionBodyNative.run calls text outer frame first after mark arguments =
      ({text, outer, frame, first, after, resultType := mark, arguments, catalog := localCatalog frame,
        expressionForm := true, locals := frame, following} : FunctionBodyNative.Frame).install := by
  have init : FunctionBodyNative.Frame.initial calls text outer frame first after mark arguments =
      ({text, outer, frame, first, after, resultType := mark, arguments, catalog := localCatalog frame,
        expressionForm := true, locals := frame} : FunctionBodyNative.Frame) := by
    unfold FunctionBodyNative.Frame.initial
    rw [decide_eq_true opened]
    rfl
  simp only [boundContext] at observed
  rw [FunctionBodyNative.run, init]
  simp only [FunctionBodyNative.implementation, FunctionBodyNative.Tree.eval,
    FunctionBodyNative.Guard.eval, decide_eq_true_eq, locals, bound, observed,
    Nat.not_le_of_gt advances, ↓reduceIte, FunctionBodyNative.Frame.install]

/-- The observed original expression result determines the entire native
outer installation. Its first formal, signature, name mask and terminal
cursor therefore come from this written declaration. -/
theorem ExpressionAt.installed {p s body} (source : ExpressionAt p s body) :
    FunctionBodyNative.declaration p.function p.file.prefixBytes s.parser p.arguments =
      finishLocal p.file.prefixBytes s.parser p.arguments body.after := by
  obtain ⟨header, opened, progress⟩ := expressionGuards source.read
  have completed : ¬((functionHeaderResult p.file.prefixBytes s.parser p.arguments).after = 0 ∨
      (functionHeaderFrame p.file.prefixBytes s.parser p.arguments).position = 0) :=
    not_or.mpr ⟨header.2.2.1, header.2.2.2.1⟩
  rw [FunctionBodyNative.declaration_at, ite_eq_right header.1, ite_eq_right header.2.1, ite_eq_right completed,
    expressionRun _ _ _ _ _ _ _ _ body.after opened header.2.2.2.1 header.2.2.2.2
      (congrArg NativeInput.Result.after source.native) progress]
  simp only [FunctionBodyNative.Frame.install, finishLocal, Bool.or_false]
  rfl

/-- Each alternative follows the native dispatcher and keeps its actual
source reading. Only an object creates an executable initializer row. -/
inductive Step (p : Program) : Cursor → Cursor → Option Declaration → Option (List Predicate.Check) → Prop
  | object (s : Cursor) (r : p.Object s) : p.choose s = some (.object r) →
      Step p s (p.afterObject s r) (some (r.val.row p.file s.parser (p.scope s)))
        (some (r.val.sourceChecks p.file s.parser s.facts p.context (p.scope s)))
  | typeDecl {s kind next} : p.choose s = some (.typeDecl kind next) →
      Step p s {s with parser := next} none (some ((kind.checks p.file.prefixBytes s.parser s.facts).map .scalarDeclaration))
  | ordinary {s next} (d : Ordinary.LocalFunction) {lengths after} : d.file = p.file →
      p.choose s = some (.function next) →
      Ordinary.LocalAt d s.parser p.arguments s.functions (functionHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after →
      Ordinary.FunctionObservations d p.function s.parser p.arguments after →
      Step p s {s with parser := next, functions := s.functions.appendLocal (d.asBody s.functions)} none
        (MainDispatch.functionChecks d p.arguments (functionHeaderFrame d.file.prefixBytes s.parser p.arguments) s.functions)
  | procedure {s next} (d : Ordinary.LocalProcedure) {lengths after} : d.file = p.file →
      p.choose s = some (.procedure next) →
      Ordinary.ProcedureAt d s.parser p.arguments s.functions s.procedures
        (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after →
      Ordinary.ProcedureObservations p.procedure d.file.prefixBytes s.parser p.arguments d.locals.control d.bound d.ready after →
      Step p s {s with parser := next, procedures := d.append s.functions s.procedures after} none
        (MainDispatch.procedureChecks d p.arguments (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) s.functions)
  | expression {s body next} : ExpressionAt p s body →
      p.choose s = some (.function next) →
      Step p s {s with
        parser := next
        functions := s.functions.appendLocal (MainDispatch.expressionBody p.file s.parser p.arguments s.functions body)} none
        (some (MainDispatch.expressionChecks p.file s.parser p.arguments s.functions body))

structure Ready (p : Program) (s : Cursor) : Prop where
  objects : StoredPrefix p.file p.context s.parser s.facts
  functions : s.functions.Valid p.context.schema
  procedures : s.procedures.Valid

def SourceRow (p : Program) (s next : Cursor) : Option Declaration → Prop
  | none => next.facts = s.facts
  | some d => d.site = p.file.site ⟨s.parser.position, next.parser.position⟩ ∧
      d.Form p.context s.facts ∧ ∃ a, d.admit p.context s.facts = some a ∧ next.facts = d.next p.context s.facts a

structure Checked (p : Program) (s next : Cursor) (row : Option Declaration) (checks : Option (List Predicate.Check))
    (args : Inputs) (stores : Stores) : Prop where
  advances : s.parser.position < next.parser.position
  bounded : next.parser.position ≤ p.file.prefixBytes.length + 1
  ready : Ready p next
  rowSource : SourceRow p s next row
  obligations : MainDispatch.Discharged checks
  execution : ∃ reached, executeDeclarations args stores row.toList = some reached ∧ next.facts.Fits args reached

private theorem skipped {p : Program} {s next : Cursor} {checks : Option (List Predicate.Check)} {args stores}
    (same : next.facts = s.facts) (forward : s.parser.position < next.parser.position)
    (bounded : next.parser.position ≤ p.file.prefixBytes.length + 1) (ready : Ready p next)
    (safe : MainDispatch.Discharged checks) (fit : s.facts.Fits args stores) :
    Checked p s next none checks args stores :=
  ⟨forward, bounded, ready, same, safe, stores, rfl, same ▸ fit⟩

theorem Step.checked {p s next row checks} (parsed : Step p s next row checks) (file : p.file.Valid)
    (start : p.file.first ≤ s.parser.position) (bound : s.parser.position ≤ p.file.prefixBytes.length + 1)
    (ready : Ready p s) {args stores} (entry : args.Fits p.context) (fit : s.facts.Fits args stores) :
    Checked p s next row checks args stores := by
  cases parsed with
  | object r selected =>
    let sc := p.scope s
    let value := r.val
    have original := storedObject_original file (s := sc) rfl ready.objects r.property
    have emitted := value.step r.property start bound ready.objects rfl original (Prefix.ready ready.functions)
    obtain ⟨v, ran, matched, nextFit, _, _⟩ := Declaration.execute entry fit emitted.form emitted.admitted
    have next := emitted.nextPrefix fit matched
    have headers := value.headerChecks_discharge r.property bound ready.objects
    have rhs := (value.row p.file s.parser sc).initializerChecks_discharge emitted.form emitted.admitted
    refine ⟨emitted.span.2.1, emitted.span.2.2, ⟨next, ready.functions, ready.procedures⟩,
      ⟨value.site p.file s.parser sc _, emitted.form, _, emitted.admitted, rfl⟩, ⟨_, rfl, ?_⟩, _, ?_, nextFit⟩
    · intro check present
      rcases List.mem_append.mp present with header | initializer
      · obtain ⟨obligation, atHeader, rfl⟩ := List.mem_map.mp header
        exact List.all_eq_true.mp headers obligation atHeader
      · obtain ⟨obligation, inValue, rfl⟩ := List.mem_map.mp initializer
        exact List.all_eq_true.mp rhs obligation inValue
    · let d := value.row p.file s.parser sc
      change ((d.read args stores).bind _) = _
      rw [show d.read args stores = some v from ran, Option.bind_some,
        ite_eq_left (d.target.conforms_of_match _ _ _ matched)]
      rfl
  | @typeDecl kind after selected =>
    have h : readMainType p.file.prefixBytes p.arguments s.parser = some (kind, after) := MainDispatch.choose_source selected
    obtain ⟨advance, bounded, stored, checked⟩ := readMainType_sound h ready.objects
    refine skipped rfl advance bounded ⟨stored, ready.functions, ready.procedures⟩ ⟨_, rfl, ?_⟩ fit
    intro check present
    obtain ⟨obligation, member, rfl⟩ := List.mem_map.mp present
    exact List.all_eq_true.mp checked obligation member
  | @ordinary after d lengths last unit selected source observed =>
    obtain ⟨rfl, success⟩ := MainDispatch.choose_source selected
    have ordinary := observed.ordinary
    rw [unit] at ordinary
    obtain ⟨progress, bounded, stored⟩ := MainDispatch.ordinaryFunction_stores ready.objects ordinary success
    exact skipped rfl progress bounded ⟨stored, source.append_valid ready.functions, ready.procedures⟩
      (MainDispatch.functionChecks_discharged source ready.functions) fit
  | @procedure after d lengths last unit selected source observed =>
    obtain ⟨rfl, success⟩ := MainDispatch.choose_source selected
    obtain ⟨progress, bounded, stored⟩ := MainDispatch.procedure_stores ready.objects success
    exact skipped rfl progress bounded ⟨stored, ready.functions, source.append_valid ready.functions ready.procedures⟩
      (MainDispatch.procedureChecks_discharged source ready.functions) fit
  | expression parsed selected =>
    obtain ⟨rfl, _⟩ := MainDispatch.choose_source selected
    rw [parsed.installed]
    obtain ⟨advance, bounded, stored, safe, raw⟩ := MainDispatch.expressionStep parsed.valid start parsed.original
      ready.functions ready.objects parsed.read
    exact skipped rfl advance bounded ⟨stored, safe, ready.procedures⟩ raw fit

end Silver.ScalarFunctions.Initializers.MainWalk
