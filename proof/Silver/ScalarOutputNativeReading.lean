module

public import Silver.ScalarOutputScanTree
public import Silver.ScalarOutputIndexedText
public import Silver.ScalarInitializerOccurrenceTables

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Compose Initializers Predicate ScalarReadEffects NativeText

private def leafChecks (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow) (v : Parsed TextReading) (atom : Atom) : Prop :=
  LeafFields v atom ∧ atom.reads = textReads origin v ∧ ∀ checker, ComponentChecks origin.names bodies flow v.value.term.components checker →
    v.value.term.term.inferLength (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow = some atom.toValueResult.lengthSummary

private def sourceReader {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (names : NamesBoundsValid origin.names.names) : TextScan.Reader text where
  ctx := origin.names
  integers := g
  read := fun p => ValueAtom.read text origin.names p (fun i => integerResult origin bodies flow (g.read i))
  accepts := leafChecks origin bodies flow
  original := by
    intro p bound positive cap
    obtain ⟨v, leaf⟩ := value_leaf origin g bodies flow p bound names positive cap
    exact ⟨v, leaf.source, leaf.cursor, leaf.fields, leaf.mask, leaf.length⟩

private theorem check_tree {text : Source} {origin : ReadEffects.Context} {g : Grammar text IntegerOperand}
    {bodies flow kind p v pieces}
    (tree : TextTree origin.names g (leafChecks origin bodies flow) kind p v pieces)
    (checker : Checker) (covered : ComponentChecks origin.names bodies flow v.value.term.components checker) :
    Parts origin.names g origin checker flow kind p v pieces ∧ TextTree origin.names g LeafFields kind p v pieces := by
  induction tree with
  | atom piece noOpen original position after accepted =>
    exact ⟨.atom piece noOpen original position after ⟨accepted.2.2 checker covered, accepted.2.1⟩,
      .atom piece noOpen original position after accepted.1⟩
  | group opening _ closing ih =>
    obtain ⟨a, b⟩ := ih covered
    exact ⟨.group opening a closing, .group opening b closing⟩
  | first _ ih =>
    obtain ⟨a, b⟩ := ih covered
    exact ⟨.first a, .first b⟩
  | append _ joined _ il ir =>
    obtain ⟨a, x⟩ := il (fun c h => covered c (List.mem_append_left _ h))
    obtain ⟨b, y⟩ := ir (fun c h => covered c (List.mem_append_right _ h))
    exact ⟨.append a joined b, .append x joined y⟩

/-- All nested calls use the final parsed occurrence table. Each component is
recovered in its original nonoverlapping source span before tables are joined. -/
theorem component_checks {file : OriginalFile} {ctx : ParseContext} {g : Grammar file.prefixBytes IntegerOperand} {kind p v}
    (bodies : Bodies) (flow : Flow) (original : g.Original (callerAt ctx) ExpressionActual.integer)
    (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (source : (textGrammar ctx g kind).At p v) :
    ComponentChecks ctx bodies flow v.value.term.components
      (checkAt (expressionActualOps (callerAt ctx)) v.value.entries bodies) := by
  have syntaxAt := textGrammar_original bounded (((textGrammar ctx g kind).recognizes bounded).mpr source)
  have parts := syntaxAt.source.parts bounded
  have facts (c : Initializers.Component IntegerOperand) (mem : c ∈ v.value.term.components) : Facts file (callerAt ctx) ExpressionActual.integer c.start c.parsed := by
    obtain ⟨first, advanced, last, child⟩ := parts.source c mem
    exact original (Nat.le_trans start first) (by have extent := parts.extent; omega) child
  intro c member
  rw [syntaxAt.entries]
  -- The first projection is independent of the concrete evaluation state.
  exact (integer_component_results facts parts.ordered member bodies bodies flow ⟨default, [], false, default, default⟩).1

/-- A successful execution of the flat native scanner determines a single
typed source expression with the same delimiters, length fields and read mask. -/
theorem native_parts_with_fields {file : OriginalFile} (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (names : NamesBoundsValid origin.names.names)
    (original : g.Original (callerAt origin.names) ExpressionActual.integer)
    (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (positive : (expression file.prefixBytes origin.names.elaborating
      (fun i => ValueAtom.read file.prefixBytes origin.names i (fun n => integerResult origin bodies flow (g.read n))) p).after ≠ 0) :
    let read := fun i => ValueAtom.read file.prefixBytes origin.names i (fun n => integerResult origin bodies flow (g.read n))
    let native := expression file.prefixBytes origin.names.elaborating read p
    ∃ v pieces, Trace file.prefixBytes origin.names.elaborating read ⟨{position := p}, noReads⟩ pieces native ∧
      Parts origin.names g origin (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow .sequence p v pieces ∧
      TextTree origin.names g LeafFields .sequence p v pieces ∧
      native.after = v.after ∧ ¬ ∃ n, ScalarExpression.SymbolAt file.prefixBytes v.after 38 n := by
  let r := sourceReader origin g bodies flow names
  let initial : Scan := ⟨{position := p}, noReads⟩
  change (tail file.prefixBytes r.ctx.elaborating r.read initial).after ≠ 0 at positive
  obtain ⟨pieces, trace⟩ := tail_trace file.prefixBytes r.ctx.elaborating r.read initial rfl positive
  have began : TextScan.Matches r p initial [] := TextScan.Stack.first .initial
  obtain ⟨v, tree, ends, stop⟩ := TextScan.Trace.finished (r := r) trace bounded began
  have plain : TextTree origin.names g (leafChecks origin bodies flow) .sequence p v pieces := tree
  have stopped : ¬ ∃ n, ScalarExpression.SymbolAt file.prefixBytes v.after 38 n := by rw [ends]; exact stop
  have parsed := plain.original bounded stopped
  obtain ⟨checked, observed⟩ := check_tree plain _ (component_checks bodies flow original start bounded parsed)
  exact ⟨v, pieces, trace, checked, observed, ends.symm, stopped⟩

theorem native_parts {file : OriginalFile} (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (names : NamesBoundsValid origin.names.names)
    (original : g.Original (callerAt origin.names) ExpressionActual.integer)
    (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (positive : (expression file.prefixBytes origin.names.elaborating
      (fun i => ValueAtom.read file.prefixBytes origin.names i (fun n => integerResult origin bodies flow (g.read n))) p).after ≠ 0) :
    let read := fun i => ValueAtom.read file.prefixBytes origin.names i (fun n => integerResult origin bodies flow (g.read n))
    let native := expression file.prefixBytes origin.names.elaborating read p
    ∃ v pieces, Trace file.prefixBytes origin.names.elaborating read ⟨{position := p}, noReads⟩ pieces native ∧
      Parts origin.names g origin (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow .sequence p v pieces ∧
      native.after = v.after ∧ ¬ ∃ n, ScalarExpression.SymbolAt file.prefixBytes v.after 38 n := by
  obtain ⟨v, pieces, trace, checked, _, cursor, stop⟩ := native_parts_with_fields origin g bodies flow p names original start bounded positive
  exact ⟨v, pieces, trace, checked, cursor, stop⟩

attribute [local irreducible] reachedSource reachedDepth NativeText.expression ValueAtom.read integerResult checkAt

theorem operandAt_readInFlow {file : OriginalFile} {ctx : ParseContext} {catalog : Visibility.Catalog}
    {model : ActiveFlow → Flow} {bodies : Bodies} {facts : ActiveFlow} {lengths : ConditionGrammar file.prefixBytes} {p : Nat}
    (op : Op) (env : ReachedContext (file := file) ctx model bodies lengths)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts) (path : facts.path.Bounded)
    (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (positive : (ValueAtom.readInFlow file ctx catalog NativeInput.ordinary facts model bodies lengths p).after ≠ 0) :
    let g := (reachedSource file ctx catalog ⟨0,0⟩ model bodies lengths).integer .allElements facts
    ∃ v, OperandAt ctx g catalog bodies (model facts) p ⟨op, v⟩
      (ValueAtom.readInFlow file ctx catalog NativeInput.ordinary facts model bodies lengths p) := by
  let g := (reachedSource file ctx catalog ⟨0,0⟩ model bodies lengths).integer .allElements facts
  have valid : (reachedSource file ctx catalog ⟨0,0⟩ model bodies lengths).Valid ctx model bodies := by
    unfold reachedSource
    exact reachedDepth_valid env _
  have original : g.Original (callerAt ctx) ExpressionActual.integer := valid.integer .allElements facts compatible path
  let origin : ReadEffects.Context := ⟨ctx, catalog, none⟩
  let atoms := fun i => ValueAtom.read file.prefixBytes ctx i (fun n => integerResult origin bodies (model facts) (g.read n))
  have native : ValueAtom.readInFlow file ctx catalog NativeInput.ordinary facts model bodies lengths p =
      expression file.prefixBytes ctx.elaborating atoms p := rfl
  rw [native] at positive ⊢
  obtain ⟨v, pieces, trace, tree, ends, stop⟩ := native_parts (file := file) origin g bodies (model facts) p
    env.names original start bounded positive
  exact ⟨v, OperandAt.of_parts (payload := ⟨op, v⟩) trace tree bounded ends stop⟩

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
