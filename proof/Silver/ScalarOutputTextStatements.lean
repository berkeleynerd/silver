module

public import Silver.ScalarOutputBasicDispatch
public import Silver.ApplicationScanReads
public import Silver.ScalarOutputTextLoop
public import Silver.ScalarCallExpressionObligations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Predicate Compose Initializers PackageBindings ApplicationPackages ScalarReadEffects

set_option maxRecDepth 4096

inductive Op | putLine | put

def Op.operation : Op → Names.Operation | .putLine => .output | .put => .partialOutput

def Op.kind : Op → BasicKind | .putLine => .output | .put => .put

def Op.start (_ : Op) (text : Source) (ctx : ParseContext) (scan : BodyScan) : BodyScan :=
  let opened := bodyToken text (Basic.outputHead text ctx scan) (.symbol "(")
  {opened with position := Names.associationAfter text opened.position false}

def Op.effect : Op → Source → Sequence.Effect | .putLine => .output | .put => .put

theorem Op.effect_valid (op : Op) (bytes : Source) (fits : bytes.length ≤ maxSourceLength)
    (printable : Bindings.Printable bytes) : (op.effect bytes).Valid := by
  cases op <;> exact ⟨fits, printable⟩

/-- Both source forms go through the same dispatch guard and selected
operation. A closed procedure can have output permission in a pure local frame. -/
theorem Op.selected {text : Source} {ctx : ParseContext} {scan : BodyScan} (op : Op)
    (chosen : Basic.kind text ctx scan = op.kind) :
    ctx.outputAllowed = true ∧ Basic.outputOperation (Basic.lineAfter text ctx scan) = op.operation := by
  dsimp only [Basic.kind] at chosen
  split at chosen
  · cases op <;> contradiction
  · split at chosen
    · rename_i guard
      have enabled := (Bool.and_eq_true_iff.mp guard).1
      split at chosen <;> rename_i line
      all_goals cases op <;> first | contradiction | exact ⟨enabled, by simp [Basic.outputOperation, Basic.outputs, line, Op.operation]⟩
    · cases op <;> repeat' first | contradiction | split at chosen

inductive Command
  | selectOutput | update (field : BasicNative.Update) | read | rejectIf (test : BasicNative.Test)
  | markInvalidOutput | mergeReads

def commands : List Command :=
  [.selectOutput, .update (.token (.symbol "(")), .update .association, .read,
   .rejectIf (.orElse .zeroValue .notFits), .markInvalidOutput, .mergeReads,
   .update .valueAfter, .update (.token (.symbol ")")), .update .output]

def Command.render : Command → List String
  | .selectOutput => Basic.outputHeadTokens
  | .update field => field.render
  | .read => Basic.readString
  | .rejectIf test => (BasicNative.guard test).render
  | .markInvalidOutput => Basic.invalidOutputTokens
  | .mergeReads => Basic.readMask "value"

/-- The common branch renders the source operand, guards and both updates. -/
theorem original_tokens : commands.flatMap Command.render = Basic.outputTokens := by
  simp only [commands, List.flatMap_cons, List.flatMap_nil, Command.render, Basic.outputTokens,
    List.append_nil, List.append_assoc]

structure Frame where
  current : ApplicationScan
  argument : NativeText.Result

abbrev Reader := ParseContext → Nat → ActiveFlow → Visibility.Catalog → NativeText.Result

def run (text : Source) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog) (read : Reader)
    (input : ApplicationScan) (s : Frame) : List Command → Basic.Outcome
  | [] => .ordinary s.current
  | cmd :: rest =>
    let frame : BasicNative.Frame :=
      {text, context := ctx, scan := input.scan, result := s.current.scan, value := s.argument.toExpressionResult}
    match cmd with
    | .selectOutput => run text ctx catalog read input
        {s with current := {s.current with scan := Basic.outputHead text ctx.model s.current.scan}} rest
    | .update field => run text ctx catalog read input
        {s with current := {s.current with scan := field.eval BasicNative.modelPrimitives frame}} rest
    | .read => run text ctx catalog read input
        {s with argument := read ctx.model s.current.scan.position s.current.scan.facts catalog} rest
    | .rejectIf test => if test.eval BasicNative.modelPrimitives frame then .returned (Basic.invalid input)
        else run text ctx catalog read input s rest
    | .markInvalidOutput => run text ctx catalog read input
        {s with current := {s.current with scan := {s.current.scan with
          outputOnInvalid := s.current.scan.outputOnInvalid || s.current.scan.facts.path.invalidReachable}}} rest
    | .mergeReads => run text ctx catalog read input
        {s with current := s.current.withReadEffect (unionReads s.current.readEffect s.argument.reads)} rest

def arm (_ : Op) (text : Source) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (read : Reader) (input : ApplicationScan) : Basic.Outcome :=
  run text ctx catalog read input ⟨input, NativeText.invalid⟩ commands

def denied (scan : BodyScan) (v : NativeText.Result) : Bool :=
  decide (v.after = 0) || !fitsLengthSummary scan.facts.path (summaryOf v.toExpressionResult)

def updated (text : Source) (input : ApplicationScan) (start : BodyScan) (v : NativeText.Result) : ApplicationScan :=
  {input.withReadEffect (unionReads input.readEffect v.reads) with
    scan := {bodyToken text {start with position := v.after} (.symbol ")") with
      output := true
      outputOnInvalid := start.outputOnInvalid || start.facts.path.invalidReachable}}

theorem arm_eq (op : Op) (text : Source) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (read : Reader) (input : ApplicationScan) :
    let start := op.start text ctx.model input.scan
    let v := read ctx.model start.position start.facts catalog
    arm op text ctx catalog read input = if denied start v then .returned (Basic.invalid input)
      else .ordinary (updated text input start v) := by
  cases op <;> rfl

def dispatch (text : Source) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (assignments : Assignments.Native.Readers text) (read : Reader) (input : ApplicationScan)
    (other : BasicKind → Basic.Outcome) : ApplicationScan :=
  Basic.dispatchBody ctx catalog assignments input fun kind => match kind with
    | .output => arm .putLine text ctx catalog read input
    | .put => arm .put text ctx catalog read input
    | kind => other kind

theorem selected (op : Op) {text ctx catalog assignments read input other}
    (positive : input.scan.position ≠ 0) (chosen : Basic.kind text ctx.model input.scan = op.kind) :
    let start := op.start text ctx.model input.scan
    let v := read ctx.model start.position start.facts catalog
    dispatch text ctx catalog assignments read input other = if denied start v then Basic.invalid input
      else Basic.finish text input (updated text input start v) := by
  dsimp only
  by_cases failed : denied (op.start text ctx.model input.scan)
      (read ctx.model (op.start text ctx.model input.scan).position (op.start text ctx.model input.scan).facts catalog) = true
  all_goals cases op <;> simp only [dispatch, Basic.dispatchBody, positive, ↓reduceIte, Basic.selected_kind,
    chosen, Op.kind, arm_eq, failed, Bool.false_eq_true]

/-- Resolve all Integer expressions through the original String or Character grammar. Each
component in the resulting table lies within this operand's original span. -/
theorem text_execution {file : OriginalFile} {ctx : ParseContext} {g : Grammar file.prefixBytes IntegerOperand}
    {kind p v} {static reached : Bodies} {flow : Flow} {state : ScalarFunctions.State} {length : LengthSummary}
    (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (original : (textGrammar ctx g kind).At p v) (integers : g.Original (callerAt ctx) ExpressionActual.integer)
    (names : NamesBoundsValid ctx.names) (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound ((callerAt ctx).Allows f))
    (path : flow.path.Bounded) (allowed : (callerAt ctx).Allows flow state)
    (inferred : v.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) v.value.entries static) flow = some length) :
    ∃ bytes, v.value.term.term.evaluateBytes ((TextNames.ofBindings ctx.names).byteStore state.values)
        (evaluateAt (expressionActualOps (callerAt ctx)) v.value.entries reached) state = some bytes ∧
      Bindings.Printable bytes ∧ length.Contains state.input.length bytes.length := by
  have parsed := textGrammar_original bounded (((textGrammar ctx g kind).recognizes bounded).mpr original)
  have parts := parsed.source.parts bounded
  have readable : ∀ e ∈ v.value.entries, e.Readable (callerAt ctx) := by
    intro e member
    rw [parsed.entries] at member
    obtain ⟨c, component, entry⟩ := List.mem_flatMap.mp member
    obtain ⟨low, advanced, high, checked⟩ := parts.source c component
    exact (integers (Nat.le_trans start low) (by have bound := parts.extent; omega) checked).readable e entry
  rw [checkAt_declarations _ _ same] at inferred
  exact v.value.term.term.length_sound (TextNames.ofBindings_describes names)
    (checked_execution (expressionActualOps_sound _) readable safe) allowed path parts.noArgument inferred

def obligations (ctx : ParseContext) (bodies : Bodies) (flow : Flow) (parsed : Parsed TextReading)
    (length : LengthSummary) : List Predicate.Obligation :=
  let checker := checkAt (expressionActualOps (callerAt ctx)) parsed.value.entries bodies
  let calls := expressionCallObligations (callerAt ctx) parsed.value.entries bodies
  parsed.value.term.term.lengthObligations (TextNames.ofBindings ctx.names) checker calls flow ++
    [.stringRange flow.path length]

theorem obligations_discharge {ctx bodies flow} {parsed : Parsed TextReading} {length : LengthSummary}
    (inferred : parsed.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) parsed.value.entries bodies) flow = some length)
    (fits : fitsLengthSummary flow.path length = true) :
    Predicate.discharged (obligations ctx bodies flow parsed length) = true := by
  rw [obligations, Predicate.discharged_append,
    parsed.value.term.term.lengthObligations_discharge
      (expressionCallObligations_complete (callerAt ctx) parsed.value.entries bodies) inferred]
  simp [Predicate.discharged, Predicate.Obligation.discharge, fits]

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
