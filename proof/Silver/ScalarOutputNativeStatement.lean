module

public import Silver.ScalarOutputNativeReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Compose Predicate ApplicationPackages

theorem Op.start_extent (op : Op) {text : Source} {ctx : ParseContext} {scan : BodyScan}
    (bounded : scan.position ≤ text.length + 1) (present : (op.start text ctx scan).position ≠ 0) :
    scan.position < (op.start text ctx scan).position ∧ (op.start text ctx scan).position ≤ text.length + 1 := by
  let called := callAfter text ctx.names scan.position op.operation ctx.scalarNames ctx.arrayTable
    (ctx.subtypeHiding.get op.operation) ctx.booleanNames ctx.contextFirst ctx.packageFirst ctx.packageAfter
  let opening := fixedAfter text called "(" false
  have equation : (op.start text ctx scan).position = Names.associationAfter text opening false := by cases op <;> rfl
  rw [equation] at present ⊢
  have paren : opening ≠ 0 := by intro zero; exact present (by rw [zero, Names.associationAfter_zero])
  have name : called ≠ 0 := by intro zero; exact paren (by simp [opening, zero, fixedAfter])
  have callBound : called ≤ text.length + 1 := Expressions.model_callAfter_valid text ctx.names scan.position
    op.operation bounded (ctx.subtypeHiding.get op.operation) ctx.booleanNames ctx.contextFirst ctx.packageFirst ctx.packageAfter
  have callAdvance := Expressions.model_callAfter_advances text ctx.names scan.position op.operation bounded name
  have openBound : opening ≤ text.length + 1 := fixedAfter_result_bound text called "(" false (by decide)
  have openAdvance := Expressions.model_fixed_advances text called "(" false callBound (by decide) paren
  have associated := Names.associationAfter_range text opening false openBound
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_trans callAdvance openAdvance) associated.1, associated.2⟩

noncomputable def ordinaryReader (file : OriginalFile) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) : Reader :=
  fun ctx p facts catalog => NativeText.ValueAtom.readInFlow file ctx catalog NativeInput.ordinary facts
    (fun f => ctx.flow f) bodies lengths p

attribute [local irreducible] NativeText.ValueAtom.readInFlow reachedSource checkAt

/-- The selected native Put or Put_Line arm supplies the source reading from
its nonzero successor alone, including the original association and delimiters. -/
theorem At.of_native {file : OriginalFile} {ctx : Predicate.Native.Context} {catalog static lengths before}
    {assignments : Assignments.Native.Readers file.prefixBytes} {other : BasicKind → Basic.Outcome} (op : Op)
    (env : ReachedContext (file := file) ctx.model (fun f => ctx.model.flow f) static lengths)
    (compatible : ScalarMetadata.OverlayCompatible ctx.model.scalarNames ctx.model.declarationCount before.scan.facts)
    (path : before.scan.facts.path.Bounded) (start : file.first ≤ before.scan.position)
    (bounded : before.scan.position ≤ file.prefixBytes.length + 1) (present : before.scan.position ≠ 0)
    (chosen : basicKind file.prefixBytes ctx.model before.scan = op.kind)
    (accepted : (dispatch file.prefixBytes ctx catalog assignments (ordinaryReader file static lengths) before other).scan.position ≠ 0) :
    ∃ v, At file ctx.model catalog static lengths before ⟨op, v⟩
      (dispatch file.prefixBytes ctx catalog assignments (ordinaryReader file static lengths) before other) := by
  let entered := op.start file.prefixBytes ctx.model before.scan
  let raw := NativeText.ValueAtom.readInFlow file ctx.model catalog NativeInput.ordinary entered.facts (fun f => ctx.model.flow f) static lengths entered.position
  have equation := selected (catalog := catalog) (assignments := assignments) (read := ordinaryReader file static lengths)
    (other := other) op present chosen
  change dispatch _ _ _ _ _ _ _ = (if denied entered raw then Basic.invalid before else Basic.finish _ before (updated _ before raw)) at equation
  have positive : raw.after ≠ 0 := by
    intro zero
    have reject : denied entered raw = true := by simp [denied, zero]
    exact accepted (by rw [equation, ite_eq_left reject]; rfl)
  have position : entered.position ≠ 0 := by
    intro zero
    apply positive
    dsimp only [raw]
    unfold NativeText.ValueAtom.readInFlow NativeText.expression
    rw [NativeText.tail, ite_eq_left zero]
    rfl
  obtain ⟨advance, inside⟩ := op.start_extent bounded position
  have factsBefore : entered.facts = before.scan.facts := op.start_facts ..
  obtain ⟨v, read⟩ := operandAt_readInFlow op env (facts := entered.facts) (by rwa [factsBefore])
    (by rwa [factsBefore]) (Nat.le_trans start (Nat.le_of_lt advance)) inside (show raw.after ≠ 0 from positive)
  refine ⟨v, At.of_dispatch present chosen (Nat.le_trans start (Nat.le_of_lt advance)) inside ?_ accepted⟩
  change OperandAt ctx.model _ catalog static (ctx.model.flow before.scan.facts) entered.position ⟨op, v⟩ raw
  rw [factsBefore] at read
  simpa only [raw, factsBefore] using read

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
