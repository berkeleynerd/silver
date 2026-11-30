module

public import Silver.ScalarCallSelectedBodies
public import Silver.ScalarCallReachedExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open PackageBindings Packages

def mainCatalog (frame : Compose.ParserState) (info : Metadata) : Visibility.Catalog :=
  ⟨.main, frame.functions, info, frame.subtypeNames, []⟩

private theorem HeaderAt.identity_pos {text ctx catalog mask p kind header}
    (source : HeaderAt text ctx catalog mask p kind header) : 0 < header.callee.identity := by
  rcases header with ⟨callee, afterName, opened⟩
  cases callee <;> exact (head_active source.head).1

/-- A complete written call resolves in the source-derived occurrence table
at its physical declaration window, before checking any actual values. -/
theorem WrittenCallAt.resolve_body {file : OriginalFile} {g : InputGrammar file.prefixBytes ReadExpression}
    {ctx catalog mask p kind call} (source : WrittenCallAt file.text ctx catalog mask g p kind call)
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    {caller : Caller} (operands : ∀ f start v, p < start → start ≤ file.prefixBytes.length + 1 →
      g.At f start v → PayloadFacts file caller start v)
    {defs packages types} (locals : Predicate.catalogSignatures catalog.locals types = defs.map Definition.signature)
    (summaries : packages.map SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length) (frame : Frame) :
    let root := call.entry file p kind ReadExpression.term
    let entries := (call.materialize file p kind).nested
    ∃ outcome, resolve entries (selectedBodies catalog defs packages frame) root.key = some outcome ∧
      outcome.body.signature = selectedSignature catalog types call.header.callee ∧ root.written.Perm outcome.arguments ∧
      outcome.arguments.map Prod.fst = List.range' (sourceSignature catalog call.header.callee).formalFirst
        (sourceSignature catalog call.header.callee).count := by
  let root := call.entry file p kind ReadExpression.term
  let entries := (call.materialize file p kind).nested
  have table := source.materialize_in_unit started bounded valid operands
  have rootLookup : lookup entries root.key = some root :=
    (lookup_unique_iff table.unique).mpr ⟨List.mem_cons_self, rfl⟩
  obtain ⟨body, bodyFound, window, signature⟩ := source.header.selected_body locals summaries completed frame
  have counts := selectedSignature_arity catalog types call.header.callee
  have length : body.signature.formals.length = (sourceSignature catalog call.header.callee).count :=
    signature ▸ counts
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
    rw [source.header.result_type]
    cases kind <;> rfl
  have present : root.key.callee.identity ≠ 0 := Nat.ne_of_gt source.header.identity_pos
  change ∃ outcome, resolve entries _ root.key = some outcome ∧ _
  refine ⟨⟨body, ordered⟩, ?_, signature, arranged.1, by simpa only [window, length] using arranged.2⟩
  unfold resolve
  have chosen : selectedBodies catalog defs packages frame root.key.callee = some body := bodyFound
  simp only [rootLookup, Option.bind_some, chosen, present, kindMatches, Bool.true_eq_false, or_self,
    ↓reduceIte, order, inside]

theorem checked_selected_main {file : OriginalFile} {ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {defs packages schema p kind flow checked} {reached : Applications.Execution} {input validInput rejected ordinary}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (operands : ∀ formal start v, p < start → start ≤ file.prefixBytes.length + 1 →
      g.At formal start v → PayloadFacts file (callerAt ctx) start v)
    (locals : DefinitionsChecked [] defs) (safe : SummaryRoutinesSafeFrom schema .empty packages)
    (accepted : checkWrittenWith file ctx catalog mask g.read (selectedBodies catalog defs packages (initialState schema))
      p kind flow = some checked)
    (execution : Applications.ExecutionSound schema ctx.names.shape ctx.analysis flow input validInput rejected reached ordinary) :
    WrittenCallAt file.text ctx catalog mask g p kind checked.original ∧
      ∃ value, checked.evaluateWith file ctx (selectedBodies catalog defs packages reached.globals) p kind
        (mainState reached input validInput) = some value ∧ checked.domain.Contains value :=
  checked_with_bodies started bounded valid operands (selectedBodies_declarations catalog defs packages (initialState schema) reached.globals)
    (fun _ _ selected _ => selectedBodies_sound locals safe execution.globals selected _) accepted _
    ⟨trivial, execution.state, _, execution.next, execution.scalars⟩

theorem checked_selected_package {file : OriginalFile} {ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {defs packages schema p kind flow checked} {reached before : SharedState} {layout : FrameLayout} {ordinary}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (operands : ∀ formal start v, p < start → start ≤ file.prefixBytes.length + 1 →
      g.At formal start v → PayloadFacts file (callerAt ctx) start v)
    (locals : DefinitionsChecked [] defs) (safe : SummaryRoutinesSafeFrom schema .empty packages)
    (accepted : checkWrittenWith file ctx catalog mask g.read (selectedBodies catalog defs packages (initialState schema))
      p kind flow = some checked)
    (closed : ctx.names.shape = Bindings.emptyShape)
    (execution : SharedStepSound schema layout ctx.analysis flow before reached ordinary) :
    WrittenCallAt file.text ctx catalog mask g p kind checked.original ∧
      ∃ value, checked.evaluateWith file ctx (selectedBodies catalog defs packages reached.globals) p kind
        (scalarState (reached.view layout)) = some value ∧ checked.domain.Contains value := by
  apply checked_with_bodies started bounded valid operands (selectedBodies_declarations catalog defs packages (initialState schema) reached.globals)
    (fun _ _ selected _ => selectedBodies_sound locals safe execution.globals selected _) accepted
  refine ⟨trivial, ?_, false, execution.allowed⟩
  change Bindings.Fits ctx.names.shape [] Bindings.emptyValues
  rw [closed]
  exact Bindings.empty_fits []

end Silver.ScalarFunctions.Occurrence
