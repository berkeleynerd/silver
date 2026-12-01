module

public import Silver.ScalarProcedureCallNativeInputs

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages ProcedureCall

def Invocation.parameter (c : Invocation) (i : Nat) := formal c.site.catalog c.site.locals c.head i

def Invocation.semantic (c : Invocation) (i : Nat) := ProcedureBindings.formalModel (c.parameter i) c.site.ctx.arrayTypes

structure Context {file : OriginalFile} (s : Sources file) (site : Site) : Prop where
  text : site.text = file.text
  flow : s.model [] site.ctx = site.ctx.flow
  readers : (reachedSource file site.ctx site.catalog NativeInput.ordinary.mask site.ctx.flow
    (s.bodies site.catalog) (s.lengths [] site.ctx)).Valid site.ctx site.ctx.flow (s.bodies site.catalog)
  compatible : ScalarMetadata.OverlayCompatible site.ctx.scalarNames site.ctx.declarationCount site.before.scan.facts
  within : site.before.scan.facts.path.Bounded
  arrays : site.ctx.ArraysReady file.prefixBytes
  body : site.ctx.elaborating = false
  base : ScalarMetadata.BaseReady site.ctx.scalarNames site.ctx.declarationCount
  flags : site.ctx.booleanNames.length ≤ BooleanBindings.maxBindings
  count : site.before.scan.facts.count = site.ctx.scalarNames.length
  locals : ProcedureBindings.ValidMetadata site.text.bytes site.locals
  library : site.catalog.library.Typed

theorem OpeningAt.window {c : Invocation} {start} (opened : OpeningAt c start) {i} (member : i ∈ c.slots) :
    0 < i ∧ c.item.formalFirst ≤ i ∧ i ≤ c.lastSlot ∧ i ≤ c.limit := by
  obtain ⟨offset, less, same⟩ := List.mem_range'.mp member
  cases opened with
  | bare count _ => omega
  | actuals _ first within count _ =>
    dsimp only [Invocation.lastSlot]
    omega

theorem Context.bounds {file} {s : Sources file} {c : Invocation} (frame : Context s c.site)
    {start i} (opened : OpeningAt c start) (member : i ∈ c.slots) : (c.parameter i).bounds.Bounded := by
  obtain ⟨positive, _, _, bound⟩ := opened.window member
  cases id : c.id with
  | localProcedure =>
    simp only [Invocation.limit, Invocation.head, id, formalLimit] at bound
    have value := (frame.locals.2.2.1 _ (ProcedureBindings.parameter_mem positive bound)).2.1
    simpa only [Invocation.parameter, Invocation.head, id, formal] using value
  | libraryProcedure =>
    simp only [Invocation.limit, Invocation.head, id, formalLimit] at bound
    have value := (Metadata.parameterAt_typed frame.library positive bound).2.2.2.2.1
    simpa only [Invocation.parameter, Invocation.head, id, formal, ApplicationPackageCalls.outputFormal] using value

structure WritableAt (site : Site) (f : ProcedureBindings.Formal) (row : Actual) : Prop where
  present : row.object.isSome = true
  target : row.target = site.target row.first f
  object : row.object = watched site.ctx row.target
  state : row.state = site.privateId row.object
  accepted : row.target.after ≠ 0

inductive ArgumentAt (file : OriginalFile) (bodies : Bodies) (site : Site)
    (f : ProcedureBindings.Formal) (row : Actual) : Option Argument → Option Target → Prop
  | expression {a} : f.mode = .input → row.object = none → row.state = 0 →
    PayloadFacts file (callerAt site.ctx) row.first a →
    Argument.check (callerAt site.ctx) bodies (site.ctx.flow site.before.scan.facts)
      (ProcedureBindings.formalModel f site.ctx.arrayTypes).domain (.expression row.first a) = true →
    ArgumentAt file bodies site f row (some (.expression row.first a)) none
  | output : f.mode = .output → WritableAt site f row → ProcedureTargetMeaning site.ctx site.before.scan.facts f row.target →
    ArgumentAt file bodies site f row none (some (procedureTargetIdentity site.ctx row.target))
  | inputOutput : f.mode = .inputOutput → WritableAt site f row → ProcedureTargetMeaning site.ctx site.before.scan.facts f row.target →
    ArgumentAt file bodies site f row (some (.inputOutput (procedureTargetIdentity site.ctx row.target)))
      (some (procedureTargetIdentity site.ctx row.target))

theorem row_argument {file} (s : Sources file) {c : Site} (context : Context s c) {p f row}
    (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (physical : row = payloadBody.eval c (originalRead s) p f) (positive : row.after ≠ 0)
    (formalBounds : f.bounds.Bounded) : ∃ input output, ArgumentAt file (s.bodies c.catalog) c f row input output := by
  have accepted : (payloadBody.eval c (originalRead s) p f).after ≠ 0 := physical ▸ positive
  by_cases input : f.mode = .input
  · obtain ⟨a, parsed, _, _, same⟩ := original_input s bounded input accepted
    have first : row.first = p := congrArg Actual.first (physical.trans same)
    have absent : row.object = none := congrArg Actual.object (physical.trans same)
    have noState : row.state = 0 := congrArg Actual.state (physical.trans same)
    unfold originalArgument at parsed
    rw [context.flow] at parsed
    obtain ⟨source, checked, _⟩ := NativeInput.readAt_checked context.readers start bounded context.compatible
      context.within context.arrays context.body parsed
    refine ⟨_, _, .expression input absent noState (first ▸ source) ?_⟩
    exact checked
  · obtain ⟨positiveTarget, present, value⟩ := writable_row input accepted
    have has : WritableAt c f row := by
      rw [physical.trans value]
      exact ⟨present, rfl, rfl, rfl, positiveTarget⟩
    have target := writable_meaning input accepted context.base context.flags context.count context.body formalBounds
    rw [← physical] at target
    cases mode : f.mode with
    | input => exact False.elim (input mode)
    | output => exact ⟨_, _, .output mode has target⟩
    | inputOutput => exact ⟨_, _, .inputOutput mode has target⟩

inductive ArgumentsAt (file : OriginalFile) (bodies : Bodies) (c : Invocation) (rows : Nat → Actual) :
    List Nat → List Argument → List Target → Prop
  | nil : ArgumentsAt file bodies c rows [] [] []
  | cons {i order arg target inputs outputs} : ArgumentAt file bodies c.site (c.parameter i) (rows i) arg target →
    ArgumentsAt file bodies c rows order inputs outputs →
    ArgumentsAt file bodies c rows (i :: order) (arg.toList ++ inputs) (target.toList ++ outputs)

theorem gather {file bodies c rows order}
    (original : ∀ i ∈ order, ∃ a t, ArgumentAt file bodies c.site (c.parameter i) (rows i) a t) :
    ∃ inputs outputs, ArgumentsAt file bodies c rows order inputs outputs := by
  induction order with
  | nil => exact ⟨[], [], .nil⟩
  | cons i order ih =>
    obtain ⟨arg, target, row⟩ := original i List.mem_cons_self
    obtain ⟨inputs, outputs, tail⟩ := ih (fun j member => original j (List.mem_cons_of_mem _ member))
    exact ⟨_, _, .cons row tail⟩

private theorem inputs_cons (f : ScalarProcedures.Formal) (rest) :
    ScalarProcedures.inputTypes (f :: rest) = if f.mode = .output then ScalarProcedures.inputTypes rest
      else f.domain :: ScalarProcedures.inputTypes rest := by
  cases f with | mk mode domain => cases mode <;> rfl

private theorem outputs_cons (f : ScalarProcedures.Formal) (rest) :
    ScalarProcedures.outputTypes (f :: rest) = if f.mode = .input then ScalarProcedures.outputTypes rest
      else f.domain :: ScalarProcedures.outputTypes rest := by
  cases f with | mk mode domain => cases mode <;> rfl

theorem ArgumentsAt.checks {file bodies c rows order inputs outputs}
    (args : ArgumentsAt file bodies c rows order inputs outputs) :
    let caller := callerAt c.site.ctx
    let sig := order.map c.semantic
    OriginalArguments file caller inputs ∧
      checkInputs (Argument.check caller bodies (c.site.ctx.flow c.site.before.scan.facts)) (ScalarProcedures.inputTypes sig) inputs = true ∧
      ScalarProcedures.checkTargets caller.analysis caller.booleans (ScalarProcedures.outputTypes sig) outputs = true := by
  dsimp only
  induction args with
  | nil => exact ⟨fun _ member => False.elim (List.not_mem_nil member), rfl, rfl⟩
  | @cons i _ _ _ _ _ entry tail ih =>
    have form : (c.semantic i).mode = ProcedureBindings.modeModel (c.parameter i).mode := rfl
    obtain ⟨original, inputsOK, outputsOK⟩ := ih
    rw [List.map_cons, inputs_cons, outputs_cons, form]
    cases entry with
    | expression mode _ _ facts checked =>
      rw [mode]
      refine ⟨fun arg member => ?_, Bool.and_eq_true_iff.mpr ⟨checked, inputsOK⟩, outputsOK⟩
      rcases List.mem_cons.mp member with rfl | rest
      · exact facts
      · exact original arg rest
    | output mode _ meaning =>
      rw [mode]
      exact ⟨original, inputsOK, Bool.and_eq_true_iff.mpr ⟨meaning.checked, outputsOK⟩⟩
    | inputOutput mode _ meaning =>
      rw [mode]
      refine ⟨fun arg member => ?_, Bool.and_eq_true_iff.mpr ⟨meaning.copyIn mode, inputsOK⟩,
        Bool.and_eq_true_iff.mpr ⟨meaning.checked, outputsOK⟩⟩
      rcases List.mem_cons.mp member with rfl | rest
      · exact meaning.readable.2
      · exact original arg rest

theorem checked_arguments {file} (s : Sources file) {c : Invocation} (frame : Context s c.site)
    (started : file.first ≤ c.after) (bounded : c.after ≤ file.prefixBytes.length + 1)
    {start parsed entries final result} (source : CallAt c (originalRead s) start parsed entries final result) :
    ∃ p : ProcedureCall.Payload, p.signature = semanticSignature c.site.catalog c.site.locals c.head c.site.ctx.arrayTypes ∧
      ArgumentsAt file (s.bodies c.site.catalog) c parsed.rows c.slots p.inputs p.outputs ∧
      OriginalArguments file (callerAt c.site.ctx) p.inputs ∧
      p.check (callerAt c.site.ctx) (s.bodies c.site.catalog) (c.site.ctx.flow c.site.before.scan.facts) =
        some (p.obligations (callerAt c.site.ctx) (s.bodies c.site.catalog) (c.site.ctx.flow c.site.before.scan.facts)) := by
  have bytes : c.site.text.bytes = file.prefixBytes := congrArg (fun t : Text => t.bytes) frame.text
  have cursor : file.first ≤ start.cursor ∧ start.cursor ≤ file.prefixBytes.length + 1 := by
    cases source.opening with
    | bare => exact ⟨started, bounded⟩
    | actuals _ _ _ _ open_ =>
      have bound : c.after ≤ c.site.text.bytes.length + 1 := bytes ▸ bounded
      have later := Expressions.model_fixed_advances c.site.text.bytes c.after "(" false bound (by decide) open_
      exact ⟨Nat.le_trans started (Nat.le_of_lt later), bytes ▸ Expressions.model_fixed_valid c.site.text.bytes c.after "(" false bound⟩
  have reached := source.traversal.reached s bytes cursor.1 cursor.2 (fun _ member =>
    let window := source.opening.window member
    ⟨window.2.1, window.2.2.1⟩)
  have rows (i : Nat) (member : i ∈ c.slots) : ∃ a t, ArgumentAt file (s.bodies c.site.catalog) c.site (c.parameter i) (parsed.rows i) a t := by
    obtain ⟨r, written, selected, stored, guard⟩ := source.formals member
    obtain ⟨span, _, physical⟩ := reached r written
    have original := stored.trans physical.payload
    rw [selected] at original
    exact row_argument s frame span.start span.bounded original guard.present (frame.bounds source.opening member)
  obtain ⟨inputs, outputs, gathered⟩ := gather rows
  obtain ⟨original, inputCheck, outputCheck⟩ := gathered.checks
  let p : ProcedureCall.Payload := ⟨semanticSignature c.site.catalog c.site.locals c.head c.site.ctx.arrayTypes, inputs, outputs⟩
  refine ⟨p, rfl, gathered, original, ?_⟩
  change (if checkInputs _ (ScalarProcedures.inputTypes (c.slots.map c.semantic)) inputs &&
    ScalarProcedures.checkTargets _ _ (ScalarProcedures.outputTypes (c.slots.map c.semantic)) outputs then some _ else none) = _
  rw [inputCheck, outputCheck]
  rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
