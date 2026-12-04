module

public import Silver.ScalarExecutableTextFrame
public import Silver.ScalarInitializerHeaderPayloadBounds
public import Silver.ScalarOutputStatementReading
public import Silver.ScalarTextAssignmentReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Packages Initializers ApplicationPackages

/-- The actual text store and function bodies at one reached statement. -/
structure TextRuntime (ctx : ParseContext) (static reached : Bodies) (store : TextStore) (state : State) : Prop where
  frame : HeaderTextFrame ctx.names store state
  printable : Bindings.Printable state.input
  capacity : state.input.length ≤ maxSourceLength
  declarations : SameDeclarations static reached
  callees : ∀ id body, reached id = some body → ∀ f, body.Sound ((callerAt ctx).Allows f)

abbrev TableBounds (ctx : ParseContext) (static reached : Bodies) (store : TextStore) (state : State)
    (entries : List (Entry ExpressionActual)) :=
  CallPayloadBounds (callerAt ctx) entries static reached ctx.names store state

theorem TextRuntime.table {file : OriginalFile} {ctx static reached store state} (runtime : TextRuntime ctx static reached store state)
    {entries} (readable : ∀ e ∈ entries, e.Readable (callerAt ctx))
    (sites : EntriesAt (HeaderEntry file.prefixBytes ctx.names) entries) : TableBounds ctx static reached store state entries :=
  callPayloadBounds runtime.frame runtime.printable runtime.capacity runtime.declarations readable runtime.callees sites

def OperandBounds (ctx : ParseContext) (static reached : Bodies) (store : TextStore) (state : State)
    (v : Parsed TextReading) (bytes : Source) : Prop :=
  v.value.term.term.SiteBounds ctx.names store (evaluateAt (expressionActualOps (callerAt ctx)) v.value.entries reached) state bytes ∧
    TableBounds ctx static reached store state v.value.entries

theorem textEntries {file : OriginalFile} {ctx : ParseContext} {g : Grammar file.prefixBytes IntegerOperand} {p v kind}
    (original : (textGrammar ctx g kind).At p v) (bounded : p ≤ file.prefixBytes.length + 1)
    (sites : EntryGrammar (HeaderEntry file.prefixBytes ctx.names) g) : EntriesAt (HeaderEntry file.prefixBytes ctx.names) v.value.entries := by
  have parsed := textGrammar_original bounded (((textGrammar ctx g kind).recognizes bounded).mpr original)
  have parts := parsed.source.parts bounded
  rw [parsed.entries]
  intro e member
  obtain ⟨c, component, inside⟩ := List.mem_flatMap.mp member
  obtain ⟨_, advanced, high, read⟩ := parts.source c component
  exact sites (Nat.le_trans (Nat.le_of_lt advanced) (Nat.le_trans high parts.extent.2)) read e inside

/-- The original String or Character reader retains the nested calls of each
Image, character index and slice endpoint. The inferred size applies to
the same bytes evaluated by the body, for each legal association. -/
theorem TextRuntime.operandAt {file : OriginalFile} {ctx static reached store state} (runtime : TextRuntime ctx static reached store state)
    {g : Grammar file.prefixBytes IntegerOperand} {p v kind flow length}
    (original : (textGrammar ctx g kind).At p v) (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (integers : g.Original (callerAt ctx) ExpressionActual.integer) (sites : EntriesAt (HeaderEntry file.prefixBytes ctx.names) v.value.entries)
    (path : flow.path.Bounded) (allowed : (callerAt ctx).Allows flow state)
    (inferred : v.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) v.value.entries static) flow = some length)
    (room : ∀ n, length.Contains state.input.length n → n ≤ maxSourceLength) :
    ∃ bytes, OperandBounds ctx static reached store state v bytes := by
  have parsed := textGrammar_original bounded (((textGrammar ctx g kind).recognizes bounded).mpr original)
  have parts := parsed.source.parts bounded
  have entries (e) (member : e ∈ v.value.entries) : e.Readable (callerAt ctx) := by
    rw [parsed.entries] at member
    obtain ⟨c, component, inside⟩ := List.mem_flatMap.mp member
    obtain ⟨low, advanced, high, read⟩ := parts.source c component
    have limit := Nat.le_trans (Nat.le_of_lt advanced) (Nat.le_trans high parts.extent.2)
    exact (integers (Nat.le_trans start low) limit read).readable e inside
  have calls := checked_execution (expressionActualOps_sound (callerAt ctx)) entries runtime.callees
  rw [checkAt_declarations _ _ runtime.declarations] at inferred
  obtain ⟨bytes, read, _, summary⟩ := v.value.term.term.length_sound (TextNames.ofBindings_describes runtime.frame.metadata)
    calls allowed path parts.noArgument inferred
  exact ⟨bytes, runtime.frame.operand calls allowed runtime.printable runtime.capacity _ inferred read (room _ summary),
    runtime.table (file := file) entries sites⟩

theorem TextRuntime.operand {file : OriginalFile} {ctx static reached store state} (runtime : TextRuntime ctx static reached store state)
    {g : Grammar file.prefixBytes IntegerOperand} {p v kind flow length}
    (original : (textGrammar ctx g kind).At p v) (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (integers : g.Original (callerAt ctx) ExpressionActual.integer) (sites : EntryGrammar (HeaderEntry file.prefixBytes ctx.names) g)
    (path : flow.path.Bounded) (allowed : (callerAt ctx).Allows flow state)
    (inferred : v.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) v.value.entries static) flow = some length)
    (room : ∀ n, length.Contains state.input.length n → n ≤ maxSourceLength) :
    ∃ bytes, OperandBounds ctx static reached store state v bytes :=
  runtime.operandAt original start bounded integers (textEntries original bounded sites) path allowed inferred room

/-- Output emits precisely the bytes of the bounds-aware original operand. -/
theorem outputBoundsAt {file : OriginalFile} {ctx catalog static reached store state lengths before payload after}
    (source : OutputStatement.At file ctx catalog static lengths before payload after)
    (sites : EntriesAt (HeaderEntry file.prefixBytes ctx.names) payload.operand.value.entries)
    (runtime : TextRuntime ctx static reached store state)
    (integers : ((reachedSource file ctx catalog ⟨0, 0⟩ ctx.flow static lengths).integer
      .allElements before.scan.facts).Original (callerAt ctx) ExpressionActual.integer)
    (path : before.scan.facts.path.Bounded) (allowed : (callerAt ctx).Allows (ctx.flow before.scan.facts) state) :
    ∃ bytes, OperandBounds ctx static reached store state payload.operand bytes ∧
      payload.emit ctx reached state = some (payload.op.effect bytes) := by
  obtain ⟨start, bounded, original⟩ := source.operand
  obtain ⟨checks, checked, _⟩ := source.checked.1
  obtain ⟨length, inferred, _, _, fits, _, _⟩ := payload.checked checked
  obtain ⟨_, permits⟩ := allowed.2.2
  obtain ⟨bytes, operand⟩ := runtime.operandAt original start bounded integers sites
    path allowed inferred (fun n within => Nat.le_trans within.2.2 (fitsLengthSummary_sound permits.1 within fits))
  exact ⟨bytes, operand, by simp only [OutputStatement.Payload.emit, operand.1.1, Option.map_some]⟩

theorem outputBounds {file : OriginalFile} {ctx catalog static reached store state before payload after}
    (source : OutputStatement.At file ctx catalog static (initializerLengths file.prefixBytes ctx) before payload after)
    (runtime : TextRuntime ctx static reached store state)
    (integers : ((reachedSource file ctx catalog ⟨0, 0⟩ ctx.flow static (initializerLengths file.prefixBytes ctx)).integer
      .allElements before.scan.facts).Original (callerAt ctx) ExpressionActual.integer)
    (path : before.scan.facts.path.Bounded) (allowed : (callerAt ctx).Allows (ctx.flow before.scan.facts) state) :
    ∃ bytes, OperandBounds ctx static reached store state payload.operand bytes ∧
      payload.emit ctx reached state = some (payload.op.effect bytes) :=
  outputBoundsAt source (textEntries source.operand.2.2 source.operand.2.1 (reachedIntegerEntries .allElements _))
    runtime integers path allowed

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
