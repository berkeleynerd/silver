module

public import Silver.ProtectedGetterGeometry
public import Silver.ScalarCallSummaryExecution
public import Silver.ApplicationPackageEffectBits
public import Silver.ScalarCallCatalogDeclarations

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Getter
open Compose PackageBindings ScalarFunctions ScalarFunctions.Occurrence

/-- Lookup in the native declaration catalogue uses the slot selected by the
protected head. The result is a declaration fact; execution is provided by the
source-checked body environment. -/
theorem HeaderAt.catalog_body {text ctx catalog position kind header}
    (source : HeaderAt text ctx catalog position kind header) (types : ArrayBindings.TypeEnvironment)
    (completed : catalog.library.completed ≤ catalog.library.routines.length) :
    CatalogDeclarations.lookup catalog types header.callee =
      some (CatalogDeclarations.declarationBody (sourceSignature catalog header.callee).formalFirst
        (selectedSignature catalog types header.callee)) := by
  rcases header with ⟨callee, after, opening⟩
  obtain ⟨id, rfl, selected⟩ := source.selected
  obtain ⟨positive, active, _, kind, _⟩ := selected.slot
  cases id with
  | zero => omega
  | succ index =>
    have inside : index < catalog.library.routines.length := by omega
    have slot : catalog.library.routineAt (index + 1) = catalog.library.routines[index] := by
      simp only [Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem inside, Option.getD_some]
    have signature := package_selectedSignature catalog types (index + 1) kind
    rw [slot] at signature
    simp only [CatalogDeclarations.lookup, show index < catalog.library.completed by omega, ↓reduceIte,
      List.getElem?_eq_getElem inside, Option.bind_some, signature]
    rw [sourceSignature, slot]

/-- An environment with the same native declarations supplies this getter's
actual body and exact formal window, regardless of its current private store. -/
theorem HeaderAt.declared_body {text ctx catalog position kind header bodies}
    (source : HeaderAt text ctx catalog position kind header) (types : ArrayBindings.TypeEnvironment)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (same : SameDeclarations (CatalogDeclarations.lookup catalog types) bodies) :
    ∃ body, bodies header.callee = some body ∧
      body.firstFormal = (sourceSignature catalog header.callee).formalFirst ∧
      body.signature = selectedSignature catalog types header.callee := by
  have declaration := same header.callee
  rw [source.catalog_body types completed, Option.map_some] at declaration
  obtain ⟨body, found, fields⟩ := Option.map_eq_some_iff.mp declaration.symm
  exact ⟨body, found, congrArg Prod.fst fields, congrArg Prod.snd fields⟩

/-- The protected resolver selects the original completed routine slot. Its
effect guard supplies the read-only function body at the caller's current
store; ordinary-name resolution is not used. -/
theorem HeaderAt.selected_body {text ctx catalog position kind header}
    (source : HeaderAt text ctx catalog position kind header) {defs packages types}
    (summaries : packages.map SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length) (frame : Frame) :
    ∃ body, selectedBodies catalog defs packages frame header.callee = some body ∧
      body.firstFormal = (sourceSignature catalog header.callee).formalFirst ∧
      body.signature = selectedSignature catalog types header.callee := by
  rcases header with ⟨callee, afterName, opened⟩
  obtain ⟨id, rfl, resolved⟩ := source.selected
  have active := resolved.slot
  have selected := ApplicationPackageCalls.completedEnvironment_lookup catalog.library id active.1 active.2.1 completed
  rw [← summaries] at selected
  simp only [lookupRoutine, Nat.ne_of_gt active.1, ↓reduceIte, List.getElem?_map] at selected
  obtain ⟨entry, member, summary⟩ := Option.map_eq_some_iff.mp selected
  have sig := congrArg RoutineEffects.signature summary
  change entry.routine.definition.signature = (catalog.library.routineAt id).signature catalog.library at sig
  rw [package_selectedSignature catalog types id active.2.2.2.1] at sig
  have empty := (Bool.and_eq_true_iff.mp source.result.2.2).1
  have writes := congrArg (fun e : RoutineEffects => e.effects.writes) summary
  change entry.effects.writes = catalog.library.effectCells (catalog.library.routineAt id).mayWrite at writes
  have noWrites : catalog.library.effectCells emptyStateSet = [] := by
    simp [Metadata.effectCells, ApplicationPackageEffects.emptyStateSet_get]
  rw [of_decide_eq_true empty, noWrites] at writes
  refine ⟨.ofPackage (sourceSignature catalog (.packageFunction id)).formalFirst (selectedSignature catalog types (.packageFunction id))
    (buildSummaryLibrary (packages.take (id - 1))).environment entry.routine.definition (fun _ => frame), ?_, rfl, rfl⟩
  simp only [selectedBodies, summaryBody, lookupRoutine, Nat.ne_of_gt active.1, ↓reduceIte,
    member, Option.bind_eq_bind, Option.bind_some, sig, writes, List.isEmpty_nil]

/-- Materializing a protected getter resolves exactly one source occurrence,
with the actual association permutation and complete formal window. -/
theorem At.resolve_bodies {file ctx catalog g position kind call}
    (source : At file ctx catalog g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (valid : file.Valid) {caller : Caller}
    (operands : ∀ formal p value, position < p → p ≤ file.prefixBytes.length + 1 →
      g.At formal p value → PayloadFacts file caller p value) {types} (bodies : Bodies)
    (selected : ∃ body, bodies call.header.callee = some body ∧
      body.firstFormal = (sourceSignature catalog call.header.callee).formalFirst ∧
      body.signature = selectedSignature catalog types call.header.callee) :
    let root := call.entry file position kind ReadExpression.term
    let entries := (call.materialize file position kind).nested
    ∃ outcome, resolve entries bodies root.key = some outcome ∧
      outcome.body.signature = selectedSignature catalog types call.header.callee ∧ root.written.Perm outcome.arguments ∧
      outcome.arguments.map Prod.fst = List.range' (sourceSignature catalog call.header.callee).formalFirst
        (sourceSignature catalog call.header.callee).count := by
  let root := call.entry file position kind ReadExpression.term
  let entries := (call.materialize file position kind).nested
  have table := source.materialize_in_unit started bounded valid operands
  have rootLookup : lookup entries root.key = some root :=
    (lookup_unique_iff table.unique).mpr ⟨List.mem_cons_self, rfl⟩
  obtain ⟨body, bodyFound, window, signature⟩ := selected
  have length : body.signature.formals.length = (sourceSignature catalog call.header.callee).count :=
    signature ▸ selectedSignature_arity catalog types call.header.callee
  have original := source.entry_bounds started bounded valid ReadExpression.term
  have permutation : (root.written.map Prod.fst).Perm (List.range' body.firstFormal body.signature.formals.length) :=
    window ▸ length ▸ original.2.2.2.1
  obtain ⟨ordered, order⟩ := formalOrder_complete permutation
  have arranged := formalOrder_spec order
  have inside : ordered.all (fun arg => arg.2.inside root.key) = true := by
    apply List.all_eq_true.mpr
    intro arg member
    have inner := original.2.2.2.2 arg (arranged.1.mem_iff.mpr member)
    exact decide_eq_true ⟨inner.1, inner.2.1, Nat.le_of_lt inner.2.2⟩
  have kindMatches : resultMatches root.key.kind body.signature.result = true := by
    rw [signature]
    change resultMatches kind (Predicate.resultType (sourceSignature catalog call.header.callee)) = true
    cases kind <;> simp only [Predicate.resultType, source.header.result.1, resultMatches]
  have present : root.key.callee.identity ≠ 0 := by
    obtain ⟨id, same, selected⟩ := source.header.selected
    change call.header.callee.identity ≠ 0
    rw [same]
    exact Nat.ne_of_gt selected.slot.1
  change ∃ outcome, resolve entries _ root.key = some outcome ∧ _
  refine ⟨⟨body, ordered⟩, ?_, signature, arranged.1, by simpa only [window, length] using arranged.2⟩
  unfold resolve
  have chosen : bodies root.key.callee = some body := bodyFound
  simp only [rootLookup, Option.bind_some, chosen, present, kindMatches, Bool.true_eq_false, or_self,
    ↓reduceIte, order, inside]

/-- Materializing a protected getter resolves exactly one source occurrence,
with the actual association permutation and complete formal window. -/
theorem At.resolve_body {file ctx catalog g position kind call}
    (source : At file ctx catalog g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (valid : file.Valid) {caller : Caller}
    (operands : ∀ formal p value, position < p → p ≤ file.prefixBytes.length + 1 →
      g.At formal p value → PayloadFacts file caller p value) {defs packages types}
    (summaries : packages.map SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length) (frame : Frame) :
    let root := call.entry file position kind ReadExpression.term
    let entries := (call.materialize file position kind).nested
    ∃ outcome, resolve entries (selectedBodies catalog defs packages frame) root.key = some outcome ∧
      outcome.body.signature = selectedSignature catalog types call.header.callee ∧ root.written.Perm outcome.arguments ∧
      outcome.arguments.map Prod.fst = List.range' (sourceSignature catalog call.header.callee).formalFirst
        (sourceSignature catalog call.header.callee).count := by
  exact source.resolve_bodies started bounded valid operands (selectedBodies catalog defs packages frame)
    (source.header.selected_body summaries completed frame)

end Silver.Packages.ProtectedObjects.Getter
