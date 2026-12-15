module

public import Silver.ScalarCallSummaryExecution
public import Silver.ScalarInitializerOccurrenceTables

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Initializers PackageBindings

private def inputComponent (arg : WrittenInput ReadExpression) : Initializers.Component ExpressionActual :=
  ⟨arg.selection.payloadFirst, ⟨arg.input.after, ⟨arg.input.value.term, arg.input.value.nested⟩⟩⟩

private def inputPayload (file : OriginalFile) (arg : WrittenInput ReadExpression) : Payload ExpressionActual :=
  ⟨(file.site ⟨arg.selection.payloadFirst, arg.input.after⟩).span, arg.input.value.term⟩

private theorem check_congr (caller : Caller) (term : ExpressionActual) {a b : Checker}
    (same : SameCalls term.calls a b) (flow : Predicate.Flow) (domain : ScalarType) :
    term.check caller a flow domain = term.check caller b flow domain := by
  let never : Evaluator := fun _ _ => none
  let state : State := ⟨Bindings.emptyValues, [], false, Integer.emptyStore, Boolean.emptyStore⟩
  cases term with
  | integer t =>
    have agree := (integer_calls_congr (ea := never) (eb := never) t same (fun _ _ _ => rfl) flow state).1
    cases domain <;> simp only [ExpressionActual.check, agree]
  | boolean t =>
    have agree := (boolean_calls_congr caller (ea := never) (eb := never) t same (fun _ _ _ => rfl) flow state).1
    cases domain <;> simp only [ExpressionActual.check, agree]
  | array => rfl

/-- Checking a payload in isolation or inside its written call has the same
result. The enclosing designator precedes it and every other argument has a
disjoint span, including after a named association changes formal order. -/
private theorem input_calls {file : OriginalFile} {ctx p kind} {call : WrittenCall ReadExpression}
    (bounds : let root := call.entry file p kind ReadExpression.term
      ∀ arg ∈ root.written, root.key.site.span.first < arg.2.span.first ∧
        arg.2.span.first < arg.2.span.after ∧ arg.2.span.after < root.key.site.span.after)
    (written : call.args.written.Pairwise (fun a b => a.input.after < b.selection.payloadFirst))
    (facts : ∀ a ∈ call.args.written, PayloadFacts file (callerAt ctx) a.selection.payloadFirst a.input)
    {a : WrittenInput ReadExpression} (member : a ∈ call.args.written) (bodies : Bodies) :
    let ops := expressionActualOps (callerAt ctx)
    let root := call.entry file p kind ReadExpression.term
    let entries := (call.materialize file p kind).nested
    SameCalls a.input.value.term.calls (checkAt ops a.input.value.nested bodies)
      (withinActual root.key (inputPayload file a) (check ops entries bodies root.key.site.width)) := by
  let ops := expressionActualOps (callerAt ctx)
  let root := call.entry file p kind ReadExpression.term
  let cs := call.args.written.map inputComponent
  let c := inputComponent a
  have components : ∀ d ∈ cs, Mixed.Facts file (callerAt ctx) id d.start d.parsed := by
    intro d dm
    obtain ⟨arg, present, rfl⟩ := List.mem_map.mp dm
    exact facts arg present
  have ordered : cs.Pairwise (fun x y => x.parsed.after ≤ y.start) :=
    List.pairwise_map.mpr (written.imp (fun h => Nat.le_of_lt h))
  have cm : c ∈ cs := List.mem_map.mpr ⟨a, member, rfl⟩
  have tables : componentEntries cs = call.nested := by
    simp [cs, componentEntries, List.flatMap_map, WrittenCall.nested, inputComponent]
  have listed : (a.selection.formal, inputPayload file a) ∈ root.written :=
    List.mem_map.mpr ⟨a, member, rfl⟩
  have room := bounds _ listed
  have limits {k : Key} (window : c.Covers file k.site) :
      k.site.Nested root.key.site ∧ (inputPayload file a).span.first ≤ k.site.span.first ∧
        k.site.span.after ≤ (inputPayload file a).span.after :=
    ⟨⟨window.1, Nat.lt_of_lt_of_le room.1 window.2.1, window.2.2.1,
      Nat.le_trans window.2.2.2 (Nat.le_of_lt room.2.2)⟩, window.2.1, window.2.2.2⟩
  have lookupEq (k : Key) (window : c.Covers file k.site) :
      lookup a.input.value.nested k = lookup (root :: call.nested) k := by
    have localEq := component_lookup components ordered cm window
    rw [tables] at localEq
    change lookup a.input.value.nested k = lookup call.nested k at localEq
    have different : root.key.site ≠ k.site :=
      fun eq => Nat.lt_irrefl _ (eq ▸ (limits window).1.2.1)
    simpa only [lookup, List.filter_cons, decide_eq_true_eq, different, ↓reduceIte] using localEq
  dsimp only
  intro k used flow
  obtain ⟨e, em, eq⟩ := (facts a member).calls k used
  have window : c.Covers file k.site := eq ▸ (facts a member).inside e em
  have inner := limits window
  have table := (call_in_window lookupEq ops bodies bodies (k.site.width + 1)).1 k window flow
  change check ops a.input.value.nested bodies (k.site.width + 1) flow k =
    withinActual root.key (inputPayload file a) (check ops (root :: call.nested) bodies root.key.site.width) flow k
  rw [withinActual, ite_eq_left inner, table]
  exact check_fuel _ _ k (Nat.lt_succ_self _) inner.1.width_lt flow

private theorem check_ordered {α : Type} (typeOf : α → ScalarType) (test : ScalarType → α → Bool)
    (args : List α) (each : ∀ a ∈ args, test (typeOf a) a = true) : checkInputs test (args.map typeOf) args = true := by
  induction args with
  | nil => rfl
  | cons head tail ih =>
    exact Bool.and_eq_true_iff.mpr ⟨each head List.mem_cons_self, ih (fun a m => each a (List.mem_cons_of_mem _ m))⟩

/-- Checking the selected body uses only the actual occurrence geometry,
formal permutation and checked payloads. Each head reader establishes those
facts independently from its source syntax. -/
theorem WrittenCall.check_resolved {file : OriginalFile} {ctx p kind}
    (call : WrittenCall ReadExpression) (bodies : Bodies) (flow : Predicate.Flow)
    (domain : Nat → ScalarType) (resolved : Resolved ExpressionActual)
    (found : resolve (call.materialize file p kind).nested bodies
      (call.entry file p kind ReadExpression.term).key = some resolved)
    (aligned : resolved.body.signature.formals = resolved.arguments.map (fun a => domain a.1))
    (permutation : (call.entry file p kind ReadExpression.term).written.Perm resolved.arguments)
    (bounds : let root := call.entry file p kind ReadExpression.term
      ∀ arg ∈ root.written, root.key.site.span.first < arg.2.span.first ∧
        arg.2.span.first < arg.2.span.after ∧ arg.2.span.after < root.key.site.span.after)
    (separated : call.args.written.Pairwise (fun a b => a.input.after < b.selection.payloadFirst))
    (inputs : ∀ a ∈ call.args.written, PayloadFacts file (callerAt ctx) a.selection.payloadFirst a.input ∧
      a.input.value.term.check (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) a.input.value.nested bodies)
        flow (domain a.selection.formal) = true) :
    checkAt (expressionActualOps (callerAt ctx)) (call.materialize file p kind).nested bodies flow
      (call.entry file p kind ReadExpression.term).key = some resolved.body.signature.result := by
  let root := call.entry file p kind ReadExpression.term
  let entries := (call.materialize file p kind).nested
  let ops := expressionActualOps (callerAt ctx)
  let test := fun formal (arg : ScalarAssociations.Entry (Payload ExpressionActual)) =>
    ops.check (withinActual root.key arg.2 (check ops entries bodies root.key.site.width)) flow formal arg.2.value
  have passed : checkInputs test resolved.body.signature.formals resolved.arguments = true := by
    rw [aligned]
    apply check_ordered
    intro arg member
    have original : arg ∈ root.written := permutation.mem_iff.mpr member
    obtain ⟨a, written, rfl⟩ := List.mem_map.mp original
    have within := input_calls bounds separated (fun a m => (inputs a m).1) written bodies
    exact (check_congr (callerAt ctx) a.input.value.term within flow (domain a.selection.formal)).symm.trans (inputs a written).2
  change check ops entries bodies (root.key.site.width + 1) flow root.key = _
  change resolve entries bodies root.key = some resolved at found
  rw [check, found, Option.bind_some, ite_eq_left passed]

/-- Original local declarations and package summaries supply the selected
body. Checking all its actuals at their written occurrences discharges the
call at the original span, for both scalar result kinds. -/
theorem WrittenCallAt.check_selected_body {file : OriginalFile} {ctx catalog mask p kind call}
    {g : InputGrammar file.prefixBytes ReadExpression} (source : WrittenCallAt file.text ctx catalog mask g p kind call)
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    {defs packages} (locals : Predicate.catalogSignatures catalog.locals ctx.arrayTypes = defs.map Definition.signature)
    (summaries : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length) (frame : ScalarFunctions.Frame) (flow : Predicate.Flow)
    (inputs : ∀ f pos v, p < pos → pos ≤ file.prefixBytes.length + 1 → g.At f pos v →
      PayloadFacts file (callerAt ctx) pos v ∧ v.value.term.check (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) v.value.nested (selectedBodies catalog defs packages frame))
        flow (Predicate.formalType f ctx.arrayTypes) = true) :
    let root := call.entry file p kind ReadExpression.term
    checkAt (expressionActualOps (callerAt ctx)) (call.materialize file p kind).nested (selectedBodies catalog defs packages frame)
      flow root.key = some (Predicate.resultType (sourceSignature catalog call.header.callee)) := by
  let root := call.entry file p kind ReadExpression.term
  let bodies := selectedBodies catalog defs packages frame
  let domain := fun slot => Predicate.formalType (sourceFormal catalog call.header.callee slot) ctx.arrayTypes
  obtain ⟨resolved, found, signature, perm, slots⟩ := source.resolve_body start bound valid
    (fun f pos v later last read => (inputs f pos v later last read).1) locals summaries completed frame
  have aligned : resolved.body.signature.formals = resolved.arguments.map (fun a => domain a.1) := by
    rw [signature]
    change (List.range' _ _).map domain = _
    rw [← slots, List.map_map]
    rfl
  have checked (a : WrittenInput ReadExpression) (m : a ∈ call.args.written) := by
    have limits := source.payload_range bound m
    have last : a.selection.payloadFirst ≤ file.prefixBytes.length + 1 :=
      Nat.le_trans (Nat.le_of_lt limits.2.1) (Nat.le_trans (Nat.le_of_lt limits.2.2.1) limits.2.2.2)
    exact inputs _ _ _ limits.1 last (source.payloads a m)
  have checkedRoot := call.check_resolved bodies flow domain resolved found aligned perm
    (source.entry_bounds start bound valid ReadExpression.term).2.2.2.2
    (source.args.separated source.header.opening (head_bounds bound source.header.head).2) checked
  rw [signature] at checkedRoot
  exact checkedRoot

end Silver.ScalarFunctions.Occurrence
