module

public import Silver.ScalarExecutableStatementBounds

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Initializers StringObjectBounds

/-- A procedure starts with no String or Character objects. The original
output expression can still group and concatenate literals and Integer images. -/
inductive ClosedOutputTerm : TextTerm → Prop
  | literal (bytes : Source) : ClosedOutputTerm (.literal bytes)
  | image (value : IntegerOperand) : ClosedOutputTerm (.image value)
  | concatenate {left right} : ClosedOutputTerm left → ClosedOutputTerm right →
    ClosedOutputTerm (.concatenate left right)

private theorem closedSyntax {text ctx g kind p stop reading}
    (source : TextSyntax text ctx g kind p stop reading) (empty : ctx.names = []) :
    ClosedOutputTerm reading.term := by
  have absent {p stop id info} (name : TextNameAt text ctx p stop id info) : False := by
    have found := name.typed
    simp only [Bindings.BindingEnvironment.get, empty, List.getElem?_nil, ite_self] at found
    contradiction
  induction source with
  | stringLiteral | characterLiteral => exact .literal _
  | image => exact .image _
  | stringName name _ _ | characterName name _ | element name _ _ _ _ _ _ | slice name _ _ _ _ _ _ _ _ _ =>
    exact False.elim (absent name)
  | grouped _ _ _ ih => exact ih
  | concatenate _ _ _ left right => exact .concatenate left right

/-- Each leaf in an emitted payload has canonical bounds in any backing
store. This includes an Image whose scalar argument contains nested calls. -/
private theorem closedLeaves {term : TextTerm} (closed : ClosedOutputTerm term)
    (actual model : TextStore) (eval : Evaluator) (state : State) {bytes}
    (ran : term.evaluateBytes model eval state = some bytes)
    (within : bytes.length ≤ maxSourceLength) (printable : Bindings.Printable bytes) :
    ∀ leaf ∈ term.leaves, leaf.LeafBounds actual model eval state 1 := by
  have canonical {leaf : TextTerm} {value : Source}
      (original : leaf.evaluate actual eval state = some (.canonical value))
      (modeled : leaf.evaluate model eval state = some (.canonical value))
      (room : value.length ≤ maxSourceLength) (valid : Bindings.Printable value) :
      leaf.LeafBounds actual model eval state 1 := by
    have good : (TextValue.canonical value).Valid := ⟨valid, (Bounds.canonical_length _).symm, canonical_bounds_valid room⟩
    exact ⟨_, _, original, modeled, rfl, good, good, Bounds.NullEquivalent.refl good.bounds, Or.inr (Int.le_refl 1)⟩
  induction closed generalizing bytes with
  | literal value =>
    cases Option.some.inj ran
    intro leaf member
    cases List.mem_singleton.mp member
    exact canonical rfl rfl within printable
  | image value =>
    obtain ⟨object, evaluated, returned⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨i, integer, same⟩ := Option.map_eq_some_iff.mp evaluated
    cases same
    cases returned
    have imageAt (store : TextStore) : (TextTerm.image value).evaluate store eval state = some (.canonical (Integer.Image.bytes i)) := by
      simp only [TextTerm.evaluate, integer, Option.map_some]
    intro leaf member
    cases List.mem_singleton.mp member
    exact canonical (imageAt actual) (imageAt model) within printable
  | concatenate _ _ left right =>
    obtain ⟨a, lhs, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b, rhs, same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    simp only [List.length_append] at within
    intro leaf member
    rcases List.mem_append.mp member with inLeft | inRight
    · exact left lhs (by omega) (fun byte h => printable byte (List.mem_append_left _ h)) leaf inLeft
    · exact right rhs (by omega) (fun byte h => printable byte (List.mem_append_right _ h)) leaf inRight

structure ClosedOutput (payload : OutputStatement.Payload) : Prop where
  term : ClosedOutputTerm payload.operand.value.term.term
  arguments : EntriesAt (WrittenArguments ClosedArgument) payload.operand.value.entries

/-- Every written callee operand has safe object and actual bounds for
any invocation state, including the separate evaluator of each nested call. -/
theorem ClosedArgument.bounds {value} (closed : ClosedArgument value) (names store eval state) :
    payloadBounds names store eval state value := by
  cases value with
  | boolean b => exact ClosedCondition.bounds closed names store eval state
  | integer | array => trivial

theorem closedOutput {file ctx catalog static lengths before payload after} (frame : ClosedTextContext ctx)
    (source : OutputStatement.At file ctx catalog static lengths before payload after)
    (sites : StatementSites file ctx (.output payload)) : ClosedOutput payload := by
  obtain ⟨_, bounded, original⟩ := source.operand
  have reading := textGrammar_original bounded ((Grammar.recognizes _ bounded).mpr original)
  exact ⟨closedSyntax reading.source frame.noNames, fun e hit a member => (sites e hit a member).closed frame⟩

/-- Every association of the emitted operand has valid Ada bounds and
produces the bytes passed to Put or Put_Line, in the modeled and actual store.
The statement execution supplies emission and validity for the reached call. -/
theorem ClosedOutput.bounds {payload : OutputStatement.Payload} (closed : ClosedOutput payload)
    (ctx : ParseContext) (reached : Bodies) (store : TextStore) (state : State) {bytes}
    (emitted : payload.emit ctx reached state = some (payload.op.effect bytes)) (valid : (payload.op.effect bytes).Valid) :
    payload.operand.value.term.term.SiteBounds ctx.names store
      (evaluateAt (expressionActualOps (callerAt ctx)) payload.operand.value.entries reached) state bytes ∧
    ∀ e ∈ payload.operand.value.entries, ∀ arg ∈ e.written, ∀ nested,
      payloadBounds ctx.names store nested state arg.2.value := by
  refine ⟨?_, fun e hit arg member nested => (closed.arguments e hit arg member).bounds _ _ nested _⟩
  obtain ⟨value, read, same⟩ := Option.map_eq_some_iff.mp emitted
  have agree : value = bytes := by
    cases op : payload.op <;> simpa only [op, OutputStatement.Op.effect, Sequence.Effect.output.injEq,
      Sequence.Effect.put.injEq] using same
  subst bytes
  have size : value.length ≤ maxSourceLength ∧ Bindings.Printable value := by
    cases op : payload.op <;> simpa only [op, OutputStatement.Op.effect, Sequence.Effect.Valid] using valid
  have leaves := closedLeaves closed.term store _ _ state read size.1 size.2
  have written := TextTerm.leafBytes_eq _ read
  have endpoint : EndpointBound 1 value.length := by
    intro first positive upper
    have room := size.1
    simp only [maxSourceLength, Integer.maxValue] at *
    omega
  refine ⟨read, ?_⟩
  intro grouped order
  obtain ⟨a, b, actual, modeled, aBytes, bBytes, aValid, bValid, bounds, _⟩ :=
    grouped.groupBounds (order.symm ▸ leaves) (by simpa only [order, written] using size.1)
      (by simpa only [order, written] using endpoint)
  rw [order, written] at aBytes
  exact ⟨a, b, actual, modeled, aBytes, bBytes.trans aBytes, aValid, bValid, bounds⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
