module

public import Silver.ScalarExecutableScalarOperands
public import Silver.ScalarControlOrdinarySourceTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Packages Initializers ApplicationPackages ControlNative

/-- A successful native guard consumed THEN after its condition. Its original
condition therefore starts within the same physical source. -/
theorem guardSites {file : OriginalFile} {ctx catalog model static before arm}
    (chosen : Control.reached file ctx catalog model static (initializerLengths file.prefixBytes ctx) before = some arm) :
    ExpressionSites file ctx (arm.condition.original.input ExpressionActual.boolean).value := by
  obtain ⟨result, read, done⟩ := Option.bind_eq_some_iff.mp chosen
  split at done
  · contradiction
  dsimp only at done
  split at done
  · contradiction
  · rename_i advanced
    cases done
    have endBound := fixedAfter_result_bound file.prefixBytes result.original.after "then" true (by decide)
    have start : before.scan.position ≤ file.prefixBytes.length + 1 :=
      Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge advanced)) endBound
    exact conditionSites .allElements start ((ConditionGrammar.recognizes _ start).mp read)

theorem guardBounds {file : OriginalFile} {ctx catalog static reached store state before arm}
    (source : Control.Original file ctx catalog ctx.flow static before arm)
    (sites : ExpressionSites file ctx (arm.condition.original.input ExpressionActual.boolean).value)
    (runtime : TextRuntime ctx static reached store state) (allowed : (callerAt ctx).Allows (ctx.flow before.scan.facts) state) :
    ExpressionBounds ctx static reached store state (arm.condition.original.input ExpressionActual.boolean).value :=
  runtime.booleanBounds sites source.reading.source source.reading.branches.checked allowed

def LoopSites (file : OriginalFile) (ctx : ParseContext) : Loops.Header → Prop
  | .counted _ low high => ExpressionSites file ctx (low.original.input ExpressionActual.integer).value ∧
      ExpressionSites file ctx (high.original.input ExpressionActual.integer).value
  | .range .. | .array .. => True

def LoopBounds (ctx : ParseContext) (static reached : Bodies) (store : TextStore) (state : State) : Loops.Header → Prop
  | .counted _ low high => TableBounds ctx static reached store state low.original.value.entries ∧
      TableBounds ctx static reached store state high.original.value.entries
  | .range .. | .array .. => True

private theorem countedSites {file : OriginalFile} {site : Loop.Site file} {p value}
    (lengths : site.lengths = initializerLengths file.prefixBytes site.ctx) (bounded : p ≤ file.prefixBytes.length + 1)
    (chosen : Counted.checkedAt file site.ctx site.catalog site.binder site.before.scan.facts site.bodies site.lengths p = some value) :
    ExpressionSites file site.ctx (value.original.input ExpressionActual.integer).value := by
  rw [lengths] at chosen
  obtain ⟨v, read, more⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_, _, final⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj final
  exact integerSites Counted.mode bounded ((Grammar.recognizes _ bounded).mp read)

theorem loopSites {file : OriginalFile} {site : Loop.Site file} {header}
    (lengths : site.lengths = initializerLengths file.prefixBytes site.ctx) (selected : site.header = some header) :
    LoopSites file site.ctx header := by
  unfold Loop.Site.header at selected
  dsimp only at selected
  split at selected
  · cases selected; trivial
  split at selected
  · cases selected; trivial
  · obtain ⟨low, first, rest⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨high, last, done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    exact ⟨countedSites lengths (loopLowerPosition_bound _ _) first,
      countedSites lengths (fixedAfter_result_bound _ _ ".." false (by decide)) last⟩

theorem loopBounds {file : OriginalFile} {ctx static reached store state header}
    (original : Loops.Header.Operands file ctx header) (sites : LoopSites file ctx header) (runtime : TextRuntime ctx static reached store state) :
    LoopBounds ctx static reached store state header := by
  cases header with
  | range | array => trivial
  | counted rev low high =>
    obtain ⟨_, lower⟩ := original.1
    obtain ⟨_, upper⟩ := original.2
    exact ⟨runtime.table (file := file) lower.readable sites.1.headers, runtime.table (file := file) upper.readable sites.2.headers⟩

open ProcedureCallNative in
/-- Each expression carries the original starting cursor used by the native
formal slot. The statement trace separately records that cursor's extent. -/
def ArgumentSites (file : OriginalFile) (ctx : ParseContext) : ProcedureCall.Argument → Prop
  | .expression first arg => first ≤ file.prefixBytes.length + 1 → ExpressionSites file ctx arg.value
  | .inputOutput _ => True

def ProcedureSites (file : OriginalFile) (ctx : ParseContext) (call : ProcedureCall.Statement) : Prop :=
  ∀ a ∈ call.payload.inputs, ArgumentSites file ctx a

open ProcedureCallNative in
private theorem slotSites {file : OriginalFile} {s : Sources file} {site : ProcedureCallNative.Site} {formal row argument}
    (lengths : s.lengths [] site.ctx = initializerLengths file.prefixBytes site.ctx)
    (read : slotInput s site formal row = some argument) : ArgumentSites file site.ctx argument := by
  cases mode : formal.mode with
  | input =>
    simp only [slotInput, mode] at read
    obtain ⟨v, parsed, rfl⟩ := Option.map_eq_some_iff.mp read
    unfold originalArgument at parsed
    rw [lengths] at parsed
    exact fun bound => nativeInputSites bound parsed
  | output => simp [slotInput, mode] at read
  | inputOutput =>
    simp only [slotInput, mode] at read
    cases Option.some.inj read
    trivial

open ProcedureCallNative in
theorem procedureSites {file : OriginalFile} {s : Sources file} {site : ProcedureCallNative.Site} {id payload}
    (lengths : s.lengths [] site.ctx = initializerLengths file.prefixBytes site.ctx) (selected : readPayload s site = some (id, payload)) :
    ProcedureSites file site.ctx (ProcedureCall.originalStatement site payload id) := by
  unfold readPayload at selected
  obtain ⟨⟨found, after⟩, _, next⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨_, _, parsed⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨r, _, done⟩ := Option.bind_eq_some_iff.mp parsed
  cases Option.some.inj done
  intro a member
  rw [ProcedureCall.originalStatement_payload] at member
  obtain ⟨_, _, read⟩ := List.mem_filterMap.mp member
  exact slotSites lengths read

open ProcedureCallNative in
private theorem originalBounded {file : OriginalFile} {s : Sources file} {site id payload after first arg}
    (chosen : ProcedureCall.Original s site id payload after) (context : Context s site)
    (member : ProcedureCall.Argument.expression first arg ∈ payload.inputs) : first ≤ file.prefixBytes.length + 1 := by
  cases chosen with
  | @statement c finish trace =>
    obtain ⟨i, active, parsed⟩ := List.mem_filterMap.mp member
    have slot := trace.call.original_slots _ context trace.headStart trace.headBound i active
    exact (slot.expression parsed).2.1 ▸ slot.bounded

theorem argumentBounded {file ctx catalog bodies layout before call after}
    (source : ProcedureCall.At file ctx catalog bodies layout before call after) {first arg}
    (member : ProcedureCall.Argument.expression first arg ∈ call.payload.inputs) : first ≤ file.prefixBytes.length + 1 := by
  cases source with
  | original chosen context _ _ _ =>
    rw [ProcedureCall.originalStatement_payload] at member
    exact originalBounded chosen context member

def ArgumentBounds (ctx : ParseContext) (static reached : Bodies) (store : TextStore) (state : State) : ProcedureCall.Argument → Prop
  | .expression _ v => ExpressionBounds ctx static reached store state v.value
  | .inputOutput _ => True

def ProcedureBounds (ctx : ParseContext) (static reached : Bodies) (store : TextStore) (state : State)
    (call : ProcedureCall.Statement) : Prop :=
  (∀ a ∈ call.payload.inputs, ArgumentBounds ctx static reached store state a) ∧
    ∃ values, call.payload.evaluateInputs (callerAt ctx) reached state = some values ∧ ArgumentsFit call.payload.inputTypes values

theorem procedureBounds {file : OriginalFile} {ctx catalog static reached store state layout before call after}
    (source : ProcedureCall.At file ctx catalog static layout before call after) (sites : ProcedureSites file ctx call)
    (runtime : TextRuntime ctx static reached store state) (allowed : (callerAt ctx).Allows (ctx.flow before.scan.facts) state) :
    ProcedureBounds ctx static reached store state call := by
  obtain ⟨original, checked, _, _⟩ := source.facts
  refine ⟨?_, call.payload.inputs_evaluated original checked runtime.declarations runtime.callees allowed⟩
  intro a member
  cases a with
  | inputOutput => trivial
  | expression start value =>
    obtain ⟨formal, accept⟩ := checkedInputMember (ProcedureCall.Payload.checked checked).1 _ member
    exact runtime.input (sites _ member (argumentBounded source member)) (original _ member) accept allowed

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
