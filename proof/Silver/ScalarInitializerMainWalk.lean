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
  native : MainDispatch.Calls

def Program.function (p : Program) : FunctionBodyNative.Calls := p.native.function
def Program.procedure (p : Program) : ProcedureBodyNative.Calls := p.native.procedure

structure Cursor where
  parser : ParserState
  facts : Facts
  functions : Prefix
  procedures : ScalarProcedures.Environment

def Program.scope (p : Program) (s : Cursor) : Scope :=
  MainDispatch.objectScope s.parser p.library s.functions

abbrev Program.Object (p : Program) (s : Cursor) := MainDispatch.ObjectAt p.file p.arguments s.parser s.facts
  p.context (p.scope s) (storedReaders p.file p.context (p.scope s) s.parser s.facts)

noncomputable def Program.choose (p : Program) (s : Cursor) :
    Option (MainDispatch.Choice (p.Object s)) :=
  MainDispatch.read p.file p.arguments s.parser s.facts p.context p.library s.functions p.function p.procedure

/-- Native object helpers are linked on this exact reached frame, including
the rejected helpers that preceded a successful object. -/
def Program.ObjectResults (p : Program) (s : Cursor) : Prop :=
  let scope := p.scope s
  let readers := storedReaders p.file p.context scope s.parser s.facts
  MainDispatch.ObjectResults p.native p.file.prefixBytes s.parser p.arguments p.library
    (fun r : p.Object s => r.val.control p.file s.parser (scope.caller p.context s.facts))
    (MainDispatch.ObjectKind.read p.file p.arguments s.parser s.facts p.context scope readers)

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
      Ordinary.ProcedureAt d s.parser p.arguments s.functions (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after →
      Ordinary.ProcedureObservations p.procedure d.file.prefixBytes s.parser p.arguments d.locals.control d.bound d.ready after.scan →
      Step p s {s with parser := next, procedures := d.append s.functions s.procedures} none
        (MainDispatch.procedureChecks d p.arguments (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) s.functions)
  | expression {s body} : ExpressionAt p s body →
      p.choose s = some (.function (finishLocal p.file.prefixBytes s.parser p.arguments body.after)) →
      Step p s {s with
        parser := finishLocal p.file.prefixBytes s.parser p.arguments body.after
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
    obtain ⟨advance, bounded, stored, safe, raw⟩ := MainDispatch.expressionStep parsed.valid start parsed.original
      ready.functions ready.objects parsed.read
    exact skipped rfl advance bounded ⟨stored, safe, ready.procedures⟩ raw fit

end Silver.ScalarFunctions.Initializers.MainWalk
