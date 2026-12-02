module

public import Silver.ScalarInitializerHeaderPayloadRows
public import Silver.ScalarInitializerHeaderConditionBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence Occurrence.Mixed Packages

/-- Boolean expressions passed to calls use the same pre-write text store as
the surrounding initializer. Nested calls use their actual's native span. -/
def payloadBounds (names : Bindings.BindingEnvironment) (store : TextStore) (eval : Evaluator)
    (state : State) : ExpressionActual → Prop
  | .boolean term => term.HeaderBounds names store eval state
  | .integer _ | .array .. => True

/-- The checker's formal-order traversal checks every written actual exactly
where the evaluator will obtain its value. -/
theorem checkedInputMember {check : ScalarType → α → Bool} {formals : List ScalarType} {actuals : List α}
    (accepted : checkInputs check formals actuals = true) : ∀ actual ∈ actuals, ∃ formal, check formal actual = true := by
  induction formals generalizing actuals with
  | nil => cases actuals with
           | nil => intro _ absent; cases absent
           | cons => contradiction
  | cons formal rest ih =>
    cases actuals with
    | nil => intro _ absent; cases absent
    | cons head tail =>
      obtain ⟨one, later⟩ := Bool.and_eq_true_iff.mp accepted
      intro actual member
      rcases List.mem_cons.mp member with rfl | within
      · exact ⟨formal, one⟩
      · exact ih later _ within

/-- Each checked call selects a reached body and evaluates its formal-order
arguments in the caller's current store. Boolean arguments retain the
evaluation and bounds of both String operands, including inside nested calls. -/
def CallPayloadBounds (caller : Caller) (entries : List (Entry ExpressionActual)) (static reached : Bodies)
    (names : Bindings.BindingEnvironment) (store : TextStore) (state : State) : Prop :=
  let ops := expressionActualOps caller
  ∀ fuel flow key domain, caller.Allows flow state →
    check ops entries static (fuel+1) flow key = some domain →
    ∃ resolved values result, resolve entries reached key = some resolved ∧
      (∀ arg ∈ resolved.arguments, payloadBounds names store
        (withinActual key arg.2 (evaluate ops entries reached fuel)) state arg.2.value) ∧
      evaluateInputs (fun arg => ops.evaluate (withinActual key arg.2 (evaluate ops entries reached fuel)) state arg.2.value)
        resolved.arguments = some values ∧ resolved.body.execute state values = some result ∧
      evaluate ops entries reached (fuel+1) state key = some result

theorem callPayloadBounds {text : Source} {caller : Caller} {entries static reached names store state}
    (frame : HeaderTextFrame names store state) (printable : Bindings.Printable state.input)
    (capacity : state.input.length ≤ maxSourceLength) (same : SameDeclarations static reached)
    (actuals : ∀ e ∈ entries, ∀ a ∈ e.written, a.2.value.Readable caller)
    (callees : ∀ id body, reached id = some body → ∀ f, body.Sound (caller.Allows f))
    (payloads : EntriesAt (HeaderEntry text names) entries) :
    CallPayloadBounds caller entries static reached names store state := by
  let ops := expressionActualOps caller
  intro fuel flow key domain allowed validated
  rw [check_declarations ops entries same] at validated
  obtain ⟨resolved, selected, tail⟩ := Option.bind_eq_some_iff.mp validated
  split at tail
  · rename_i checked
    obtain ⟨row, found, body, order, _⟩ := resolve_source selected
    have readable := actuals row (lookup_mem found)
    have sources := payloads row (lookup_mem found)
    have nested := check_sound (expressionActualOps_sound caller) actuals callees fuel
    obtain ⟨values, inputRead, actualDomains⟩ := inputs_sound (evaluate := fun arg =>
      ops.evaluate (withinActual key arg.2 (evaluate ops entries reached fuel)) state arg.2.value)
      (fun formal arg member accept => expressionActualOps_sound caller _ _ (nested.within key arg.2) flow formal arg.2.value
        (readable arg (order.mem_iff.mpr member)) accept state allowed) checked
    obtain ⟨result, ran, resultFits⟩ := callees key.callee _ body flow state allowed values actualDomains
    refine ⟨resolved, values, result, selected, ?_, inputRead, ran, ?_⟩
    · intro arg member
      obtain ⟨formal, accept⟩ := checkedInputMember checked arg member
      have source := sources arg (order.mem_iff.mpr member)
      have canRead := readable arg (order.mem_iff.mpr member)
      cases arg with
      | mk slot payload =>
        cases payload with
        | mk span arg =>
          cases arg with
          | integer | array => trivial
          | boolean term =>
            obtain ⟨parse, names, sites⟩ := source
            cases formal with
            | integer | array => contradiction
            | boolean =>
              obtain ⟨branches, analyzed⟩ := Option.isSome_iff_exists.mp accept
              have proven := BooleanOperand.headerBounds (names.symm ▸ frame) (nested.within key _) allowed printable capacity
                term sites canRead analyzed
              exact names ▸ proven
    · have arguments := (checkArguments_iff _ _).mpr actualDomains
      have returned := (ScalarType.contains_iff _ _).mpr resultFits
      change evaluate ops entries reached (fuel + 1) state key = some result
      simp only [evaluate, selected, Option.bind_some, inputRead, arguments, ↓reduceIte, ran, returned]
  · contradiction

/-- The general call-argument guarantee at the pre-write store of one
declaration. The original initializer API retains its selected scope. -/
def Scope.PayloadBounds (scope : Scope) (ctx : EntryContext) (facts : Facts) (args : Inputs) (stores : Stores)
    (names : Bindings.BindingEnvironment) : Prop :=
  CallPayloadBounds (scope.caller ctx facts) scope.entries (scope.earlier (initialState ctx.schema))
    (scope.earlier args.globals) names stores.texts (scope.state args stores)

theorem Scope.payloadBounds {file : OriginalFile} {parser : ParserState} {scope : Scope} {ctx facts args stores}
    (entry : Inputs.Fits args ctx) (fit : Facts.Fits facts args stores) (prefixRows : StoredTextPrefix parser facts)
    (origins : facts.texts.DynamicBounds args.input stores.texts) (ready : scope.Ready ctx (scope.caller ctx facts))
    (payloads : EntriesAt (HeaderEntry file.prefixBytes parser.names) scope.entries) :
    scope.PayloadBounds ctx facts args stores parser.names := by
  have frame : HeaderTextFrame parser.names stores.texts (scope.state args stores) :=
    ⟨prefixRows.count, prefixRows.metadata, prefixRows.names ▸ fit.texts, prefixRows.names ▸ origins, fun _ => rfl⟩
  exact callPayloadBounds frame entry.printable entry.capacity (ready.earlier.declarations _ _) ready.actuals
    (fun _ _ earlier _ => ready.earlier.sound entry.globals earlier _) payloads

end Silver.ScalarFunctions.Initializers
