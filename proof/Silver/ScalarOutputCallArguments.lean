module

public import Silver.ScalarOutputCallEffects
public import Silver.ScalarCallSummaryExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open ScalarReadEffects ScalarExpression.Native PackageBindings

/-- `Read_Many_Inputs` accumulates effects in written order. Each argument
contributes its own expression reads and the nested actuals attached to it. -/
def writtenReads (ctx : ReadEffects.Context) (written : List (WrittenInput ReadExpression)) : ReadEffect :=
  (written.map fun arg => ReadEffects.complete ctx arg.input.value.term arg.input.value.nested).foldl unionReads noReads

private theorem separate_actual_reads (ctx : ReadEffects.Context) (written : List (WrittenInput ReadExpression)) :
    writtenReads ctx written = unionReads (collectReads (written.map fun arg => ReadEffects.actual ctx arg.input.value.term))
      (collectReads ((written.flatMap fun arg => arg.input.value.nested).map (ReadEffects.arguments ctx))) := by
  rw [writtenReads, collectReads_foldl]
  induction written with
  | nil => exact (unionReads_empty_left noReads noReads_canonical).symm
  | cons head tail ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, collectReads_append, ReadEffects.complete] at ih ⊢
    let a := ReadEffects.actual ctx head.input.value.term
    let b := collectReads (head.input.value.nested.map (ReadEffects.arguments ctx))
    let c := collectReads (tail.map fun arg => ReadEffects.actual ctx arg.input.value.term)
    let d := collectReads ((tail.flatMap fun arg => arg.input.value.nested).map (ReadEffects.arguments ctx))
    change unionReads (unionReads a b) (collectReads _) = unionReads (unionReads a c) (unionReads b d)
    rw [ih]
    change unionReads (unionReads a b) (unionReads c d) = unionReads (unionReads a c) (unionReads b d)
    rw [unionReads_assoc, ← unionReads_assoc b c d, unionReads_comm b c, unionReads_assoc c b d, ← unionReads_assoc]

/-- The caller's own occurrence is never counted as an actual. A local or
package head supplies the callee effect once, after all its arguments. -/
theorem WrittenCall.complete_effect (call : WrittenCall ReadExpression) (file : OriginalFile) (p : Nat)
    (kind : FunctionBindings.ScalarKind) (ctx : ReadEffects.Context) :
    let read := call.materialize file p kind
    ReadEffects.complete ctx read.term read.nested =
      unionReads (writtenReads ctx call.args.written) (ReadEffects.calleeRead ctx (call.entry file p kind ReadExpression.term).key) := by
  cases kind <;> simp only [WrittenCall.materialize, ReadExpression.call, ReadEffects.complete,
    ReadEffects.actual, ReadEffects.integer, ReadEffects.boolean, WrittenCall.entry, WrittenCall.nested,
    List.map_cons, ReadEffects.arguments, List.map_map, Function.comp_def, separate_actual_reads]
  all_goals apply unionReads_comm

/-- The typed denotation of the source `Call_Value` has exactly the complete
mask of the materialized call for *every* watch, including nonstate objects. -/
theorem WrittenCall.full_call_value_of_advanced {file : OriginalFile} {ctx : Predicate.ParseContext} {catalog : Visibility.Catalog}
    {p kind} (call : WrittenCall ReadExpression) (advanced : p < call.args.after) (watch : WatchedObject) :
    let effects : ReadEffects.Context := ⟨ctx, catalog, watch⟩
    let original := call.materialize file p kind
    let inputReads := writtenReads effects call.args.written
    let locals : OutputReadEffects.Context := ⟨catalog, watch, ⟨0, 0⟩, kind, false, some call.header.callee, call.args.after, inputReads⟩
    OutputReadEffects.callBody.eval OutputReadEffects.modelCalls locals =
      ⟨⟨call.args.after, (sourceSignature catalog call.header.callee).resultBounds, 1, false⟩,
        ReadEffects.complete effects original.term original.nested⟩ := by
  let effects : ReadEffects.Context := ⟨ctx, catalog, watch⟩
  let inputReads := writtenReads effects call.args.written
  let locals : OutputReadEffects.Context := ⟨catalog, watch, ⟨0, 0⟩, kind, false, some call.header.callee, call.args.after, inputReads⟩
  have canonical : inputReads.Canonical := by
    change (writtenReads _ _).Canonical
    rw [writtenReads, collectReads_foldl]
    exact collectReads_canonical _
  have nonzero : locals.after ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
  have returned := OutputReadEffects.call_collector locals ctx (call.entry file p kind ReadExpression.term).key rfl canonical
  rw [ite_eq_right nonzero] at returned
  change OutputReadEffects.callBody.eval OutputReadEffects.modelCalls locals = _
  rw [returned, call.complete_effect]
  rfl

theorem WrittenCallAt.full_call_value {file : OriginalFile} {ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {p kind call} (source : WrittenCallAt file.text ctx catalog mask g p kind call) (bounded : p ≤ file.prefixBytes.length + 1)
    (watch : WatchedObject) :
    let effects : ReadEffects.Context := ⟨ctx, catalog, watch⟩
    let original := call.materialize file p kind
    let inputReads := writtenReads effects call.args.written
    let locals : OutputReadEffects.Context := ⟨catalog, watch, ⟨0, 0⟩, kind, false, some call.header.callee, call.args.after, inputReads⟩
    OutputReadEffects.callBody.eval OutputReadEffects.modelCalls locals =
      ⟨⟨call.args.after, (sourceSignature catalog call.header.callee).resultBounds, 1, false⟩,
        ReadEffects.complete effects original.term original.nested⟩ :=
  call.full_call_value_of_advanced (source.bounds bounded).1 watch

end Silver.ScalarFunctions.Occurrence
