module

public import Silver.ScalarCallConditionNativeWorkers

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Workers
open Predicate ScalarReadEffects

/-- The complete physical result fits the discriminated local object at this
call, and both active flows are legal operands of the next native reader. -/
structure Slot (args : Inputs) (count : Nat) (result : Result) : Prop where
  shape : ResultShape count result
  valid : args.validCondition result

theorem Refinement.model_slot {models outputs} (verified : Refinement models outputs) (s : Stage)
    {args : Inputs} {p facts count} (legal : args.outputDomain p facts count) :
    Slot args count (models.read s args.frame p facts) := by
  obtain ⟨shape, valid, _, same, _⟩ := verified.read s args p facts count legal
  exact same ▸ ⟨shape, valid⟩

theorem Slot.selected {args : Inputs} {count left} (slot : Slot args count left) (op : ChainKind)
    {incoming : ActiveFlow} (valid : Predicate.Native.ValidFlow args.context incoming) (size : incoming.count = count) :
    Predicate.Native.ValidFlow args.context (chainContext left.value op incoming) ∧
      (chainContext left.value op incoming).count = count := by
  obtain ⟨self, yes, no, _⟩ := slot.shape
  cases op
  · exact ⟨slot.valid.1, yes.trans self⟩
  · exact ⟨slot.valid.2, no.trans self⟩
  all_goals exact ⟨valid, size⟩

theorem Slot.joined {args : Inputs} (ready : args.valid) {count left right} (l : Slot args count left) (r : Slot args count right)
    (op : ChainKind) {incoming : ActiveFlow} (valid : Predicate.Native.ValidFlow args.context incoming) (size : incoming.count = count) :
    Slot args count ((tailBody.combined.select op).eval incoming left right) := by
  obtain ⟨ls, ly, ln, _⟩ := l.shape
  obtain ⟨rs, ry, rn, _⟩ := r.shape
  have yes := (ly.trans ls).trans (ry.trans rs).symm
  have no := (ln.trans ls).trans (rn.trans rs).symm
  have base := ready.2.1.base
  have masks : (modelUnionBody.eval left.reads right.reads).Canonical := by
    rw [model_union_reads]; exact unionReads_canonical ..
  cases op
  · exact ⟨⟨ls, (ry.trans rs).trans ls.symm, (ActiveFlow.join_count _ _ no).trans ln, masks⟩,
      r.valid.1, Predicate.Native.ValidFlow.join base l.valid.2 r.valid.2⟩
  · exact ⟨⟨ls, (ActiveFlow.join_count _ _ yes).trans ly, (rn.trans rs).trans ls.symm, masks⟩,
      Predicate.Native.ValidFlow.join base l.valid.1 r.valid.1, r.valid.2⟩
  all_goals exact ⟨⟨ls, size.trans ls.symm, size.trans ls.symm, masks⟩, valid, valid⟩

/-- Exact domain of the Condition_Tail expression. Its declared Operator
excludes No_Chain. Its incoming cursor and read effect may be zero or invalid. -/
def Inputs.tailDomain (args : Inputs) (left : Result) (incoming : ActiveFlow) (start : Nat) : Prop :=
  args.valid ∧ Slot args left.count left ∧ left.value.after ≤ args.text.length + 1 ∧
    Predicate.Native.ValidFlow args.context incoming ∧ incoming.count = left.count ∧ start ≤ args.text.length + 1

structure Definitions (args : Inputs) (models : Models) : Prop where
  tail : ∀ left op seen incoming start, args.tailDomain left incoming start →
    models.tail args.frame left op seen incoming start = tailBody.eval (models.read .relation) models.tail
      args.frame left op seen incoming start
  condition : ∀ p facts, args.outputDomain p facts facts.count →
    models.read .condition args.frame p facts = conditionBody.eval (models.read .relation) models.tail args.frame p facts

def RelationMeaning (args : Inputs) (models : Models) (g : ConditionGrammar args.text) : Prop :=
  ∀ p facts, args.outputDomain p facts facts.count →
    models.read .relation args.frame p facts = project args.effects facts (g.read facts p)

/-- Source-ordered visits strictly advance even when a later operand rejects. -/
theorem visit_span {g : ConditionGrammar text} {p facts initial first chained} (bounded : p ≤ text.length + 1)
    (read : g.read facts p = some initial) {op seen left} (visit : Visit g p facts initial first chained op seen left) :
    p < left.original.after ∧ left.original.after ≤ text.length + 1 := by
  induction visit with
  | entry => exact g.bounds bounded ((g.recognizes bounded).mp read)
  | next _ token _ right _ ih =>
    have mark := (logical text).bounds ih.2 (((logical text).recognizes ih.2).mp token)
    have child := g.bounds mark.2 ((g.recognizes mark.2).mp right)
    exact ⟨Nat.lt_trans ih.1 (Nat.lt_trans mark.1 child.1), child.2⟩

def RelationFrom (args : Inputs) (models : Models) (g : ConditionGrammar args.text) (start : Nat) : Prop :=
  ∀ p facts, start ≤ p → args.outputDomain p facts facts.count →
    models.read .relation args.frame p facts = project args.effects facts (g.read facts p)

/-- Every physical Right declaration uses Result.Count, also when its reader
rejects. The next aggregate is built only from a result fitting that slot. -/
theorem visited_slots_from {models outputs} (verified : Refinement models outputs) {args : Inputs} {g : ConditionGrammar args.text}
    {p facts} (source : RelationFrom args models g p) (legal : args.outputDomain p facts facts.count)
    {initial} (read : g.read facts p = some initial) {op seen left}
    (visit : Visit g p facts initial .shortAnd false op seen left) :
    Slot args facts.count (accepted args.effects facts.count left) ∧ left.original.after ≤ args.text.length + 1 := by
  induction visit with
  | entry =>
    have entry := verified.model_slot .relation legal
    rw [source _ _ (Nat.le_refl _) legal, read] at entry
    exact ⟨entry, (g.bounds legal.2.1 ((g.recognizes legal.2.1).mp read)).2⟩
  | @next _ _ before next selected right prior token _ readRight _ ih =>
    have span := (logical args.text).bounds ih.2 (((logical args.text).recognizes ih.2).mp token)
    let flow := chainContext before.result selected facts
    have step := ih.1.selected selected legal.2.2.1 rfl
    have input : args.outputDomain next flow facts.count := ⟨legal.1, span.2, step.1, step.2.symm⟩
    have child := verified.model_slot .relation input
    have reached := visit_span legal.2.1 read prior
    have nativeRight := source next flow (Nat.le_of_lt (Nat.lt_trans reached.1 span.1)) ⟨legal.1, span.2, step.1, rfl⟩
    rw [nativeRight, readRight] at child
    change Slot args facts.count (accepted args.effects flow.count right) at child
    have merged := ih.1.joined legal.1 child selected legal.2.2.1 rfl
    rw [tail_combined] at merged
    exact ⟨merged, (g.bounds span.2 ((g.recognizes span.2).mp readRight)).2⟩

theorem visited_equations_from {models outputs} (verified : Refinement models outputs) {args : Inputs} {g : ConditionGrammar args.text}
    (definitions : Definitions args models) {p facts} (source : RelationFrom args models g p)
    (legal : args.outputDomain p facts facts.count) {initial} (read : g.read facts p = some initial) :
    VisitedEquations args.frame args.effects g (models.read .relation) models.tail p facts facts.count initial .shortAnd false where
  step visit := by
    obtain ⟨slot, bounded⟩ := visited_slots_from verified source legal read visit
    exact definitions.tail _ _ _ _ _ ⟨legal.1, slot, bounded, legal.2.2.1, rfl, legal.2.1⟩
  relation visit token _ := by
    obtain ⟨slot, bounded⟩ := visited_slots_from verified source legal read visit
    have span := (logical args.text).bounds bounded (((logical args.text).recognizes bounded).mp token)
    have reached := visit_span legal.2.1 read visit
    exact source _ _ (Nat.le_of_lt (Nat.lt_trans reached.1 span.1)) ⟨legal.1, span.2, (slot.selected _ legal.2.2.1 rfl).1, rfl⟩

theorem worker_condition_from {models outputs} (verified : Refinement models outputs) {args : Inputs} {g : ConditionGrammar args.text}
    (definitions : Definitions args models) {p facts count} (relation : RelationFrom args models g p)
    (legal : args.outputDomain p facts count) :
    outputs.read .condition args p facts count = project args.effects facts ((conditionChain g).read facts p) := by
  have input : args.outputDomain p facts facts.count := ⟨legal.1, legal.2.1, legal.2.2.1, rfl⟩
  exact condition_projection verified args p facts count legal g (definitions.condition p facts input)
    (relation p facts (Nat.le_refl _) input) (fun _ read => visited_equations_from verified definitions relation input read)


theorem visited_slots {models outputs} (verified : Refinement models outputs) {args : Inputs} {g : ConditionGrammar args.text}
    (source : RelationMeaning args models g) {p facts} (legal : args.outputDomain p facts facts.count)
    {initial} (read : g.read facts p = some initial) {op seen left}
    (visit : Visit g p facts initial .shortAnd false op seen left) :
    Slot args facts.count (accepted args.effects facts.count left) ∧ left.original.after ≤ args.text.length + 1 :=
  visited_slots_from verified (fun q f _ => source q f) legal read visit

theorem visited_equations {models outputs} (verified : Refinement models outputs) {args : Inputs} {g : ConditionGrammar args.text}
    (definitions : Definitions args models) (source : RelationMeaning args models g)
    {p facts} (legal : args.outputDomain p facts facts.count) {initial} (read : g.read facts p = some initial) :
    VisitedEquations args.frame args.effects g (models.read .relation) models.tail p facts facts.count initial .shortAnd false :=
  visited_equations_from verified definitions (fun q f _ => source q f) legal read

theorem worker_condition {models outputs} (verified : Refinement models outputs) {args : Inputs} {g : ConditionGrammar args.text}
    (definitions : Definitions args models) (relation : RelationMeaning args models g) {p facts count}
    (legal : args.outputDomain p facts count) :
    outputs.read .condition args p facts count = project args.effects facts ((conditionChain g).read facts p) :=
  worker_condition_from verified definitions (fun q f _ => relation q f) legal

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Workers

