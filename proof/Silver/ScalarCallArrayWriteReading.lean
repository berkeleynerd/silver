module

public import Silver.ScalarCallArrayWriteStorage
public import Silver.ScalarOutputBasicDispatch
public import Silver.ApplicationScanReads

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWrite
open Predicate Compose ApplicationPackages

structure Reading where
  item : ArrayBindings.Binding
  index : CheckedInteger
  value : ParsedInput ReadExpression

def Reading.payload (r : Reading) : Payload :=
  ⟨r.item, r.index.bounds, r.index.original.input ExpressionActual.integer, r.value⟩

def Reading.formal (r : Reading) : FunctionBindings.Formal :=
  ⟨0, 0, if r.item.isBoolean then .boolean else .integer, r.item.componentBounds, 0⟩

def Reading.valueStart (r : Reading) (text : Source) : Nat :=
  fixedAfter text (fixedAfter text r.index.original.after ")" false) ":=" false

def Reading.kind (r : Reading) : BasicKind :=
  if r.item.isBoolean then .booleanArrayAssignment else .arrayAssignment

/-- The original assignment leaves flow facts and the scalar write mask
unchanged, while merging both independently checked operand read masks. -/
def Reading.finish (r : Reading) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (before : ApplicationScan) : ApplicationScan :=
  let reads := ReadEffects.complete ⟨ctx, catalog, none⟩ r.payload.subscript.value.term r.payload.subscript.value.nested
  let value := ReadEffects.complete ⟨ctx, catalog, none⟩ r.value.value.term r.value.value.nested
  let written := before.withReadEffect (ScalarReadEffects.unionReads before.readEffect (ScalarReadEffects.unionReads reads value))
  {written with scan := {before.scan with position := r.value.after, assigned := true}}

theorem Reading.finishFacts {r : Reading} {text : Source} {ctx : ParseContext}
    {catalog : Visibility.Catalog} {before : ApplicationScan}
    (progress : before.scan.position <
      (bodyToken text (r.finish ctx catalog before).scan (.symbol ";")).position) :
    (Basic.finish text before (r.finish ctx catalog before)).scan.facts = before.scan.facts := by
  simp only [Basic.finish, Nat.not_le.mpr progress, ↓reduceIte]
  rfl

structure At (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (lengths : ConditionGrammar file.prefixBytes) (before : BodyScan) (r : Reading) : Prop where
  target : r.item = ArrayBindings.binding ctx.arrayNames (arrayTarget file.prefixBytes ctx before.position)
  present : arrayTarget file.prefixBytes ctx before.position ≠ 0
  mutable : r.item.mutable = true
  index : checkInteger
    ((reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) static lengths).integer .noElements before.facts)
    (callerAt ctx) static (arrayIndexStart file.prefixBytes before) (ctx.flow before.facts) = some r.index
  contained : ArrayBindings.contains r.item r.index.bounds = true
  budget : r.index.original.value.term.readCount < ScalarExpression.maxOperands
  value : NativeInput.readAt file ctx catalog NativeInput.ordinary before.facts (fun f => ctx.flow f)
    static lengths r.formal (r.valueStart file.prefixBytes) = some r.value
  start : file.first ≤ arrayIndexStart file.prefixBytes before
  bounded : arrayIndexStart file.prefixBytes before ≤ file.prefixBytes.length + 1
  valueFirst : file.first ≤ r.valueStart file.prefixBytes
  valueBounded : r.valueStart file.prefixBytes ≤ file.prefixBytes.length + 1
  compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount before.facts
  within : before.facts.path.Bounded

theorem At.member {file ctx catalog static lengths before r}
    (source : At file ctx catalog static lengths before r) : r.item ∈ ctx.arrayNames := by
  have bounded : arrayTarget file.prefixBytes ctx before.position ≤ ctx.arrayNames.length := by
    unfold arrayTarget
    dsimp only
    split
    · exact Nat.zero_le _
    · exact ArrayBindings.lookup_bound ..
  rw [source.target]
  exact ArrayBindings.binding_mem (Nat.pos_of_ne_zero source.present) bounded

attribute [local irreducible] reachedSource NativeInput.readAt

theorem At.checked {file ctx catalog static lengths before r}
    (source : At file ctx catalog static lengths before r)
    (readers : (reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) static lengths).Valid
      ctx (fun f => ctx.flow f) static)
    (arrays : ctx.ArraysReady file.prefixBytes) (body : ctx.elaborating = false) :
    PayloadFacts file (callerAt ctx) (arrayIndexStart file.prefixBytes before) r.payload.subscript ∧
      PayloadFacts file (callerAt ctx) (r.valueStart file.prefixBytes) r.value ∧
      ∃ checks, r.payload.check (callerAt ctx) static (ctx.flow before.facts) = some checks ∧
        discharged checks = true := by
  have indexRead := source.index
  unfold checkInteger at indexRead
  obtain ⟨parsed, raw, tail⟩ := Option.bind_eq_some_iff.mp indexRead
  obtain ⟨bounds, inferred, done⟩ := Option.bind_eq_some_iff.mp tail
  have same : (⟨parsed, bounds⟩ : CheckedInteger) = r.index := Option.some.inj done
  have originalEq : parsed = r.index.original := congrArg CheckedInteger.original same
  have boundsEq : bounds = r.index.bounds := congrArg CheckedInteger.bounds same
  change parsed.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) parsed.value.entries static)
    (ctx.flow before.facts) = some bounds at inferred
  rw [originalEq, boundsEq] at inferred
  rw [originalEq] at raw
  have original := readers.integer .noElements before.facts source.compatible source.within source.start source.bounded
    (((reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) static lengths).integer .noElements before.facts).recognizes source.bounded |>.mp raw)
  have containment := source.contained
  simp only [ArrayBindings.contains, decide_eq_true_eq] at containment
  have nonempty : r.index.bounds.isEmpty = false := by
    simp only [Integer.Interval.isEmpty, decide_eq_false_iff_not]
    exact Int.not_lt.mpr containment.1
  have indexCheck : r.payload.subscript.value.term.check (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) r.payload.subscript.value.nested static)
        (ctx.flow before.facts) (.integer r.payload.indices) = true := by
    simp [Reading.payload, Parsed.input, ExpressionActual.check, inferred, nonempty, Integer.Interval.included]
  have valid := (arrays.member_valid source.member).2.1.1
  have descriptor : r.item.viewDescriptor.Valid := by
    unfold ArrayBindings.Binding.viewDescriptor
    split
    · exact ArrayBindings.binding_descriptor_valid valid
    · exact ArrayBindings.binding_descriptor_valid valid
  have boundsCheck : Integer.arrayIndexCheck r.item.viewDescriptor r.index.bounds = true := by
    have sameBounds : r.item.viewDescriptor.bounds = r.item.bounds := by
      unfold ArrayBindings.Binding.viewDescriptor ArrayBindings.Binding.descriptor
      split <;> rfl
    unfold Integer.arrayIndexCheck
    apply decide_eq_true
    rw [sameBounds]
    exact ⟨descriptor, containment⟩
  obtain ⟨valueSource, valueCheck, _⟩ := NativeInput.readAt_checked readers source.valueFirst source.valueBounded
    source.compatible source.within arrays body source.value
  have domain : formalType r.formal ctx.arrayTypes = r.payload.domain := by
    cases flag : r.item.isBoolean <;>
      simp [formalType, Reading.formal, Reading.payload, Payload.domain, flag]
  rw [domain] at valueCheck
  change Integer.arrayIndexCheck r.payload.item.viewDescriptor r.payload.indices = true at boundsCheck
  change r.payload.value.value.term.check (callerAt ctx)
    (checkAt (expressionActualOps (callerAt ctx)) r.payload.value.value.nested static)
      (ctx.flow before.facts) r.payload.domain = true at valueCheck
  have storage := (r.payload.sourceStorage (facts := before.facts) arrays source.member source.mutable body).1
  have checked : r.payload.check (callerAt ctx) static (ctx.flow before.facts) =
      some (r.payload.obligations (callerAt ctx) static (ctx.flow before.facts)) := by
    simp only [Payload.check, storage, indexCheck, boundsCheck, valueCheck, Bool.and_self, ↓reduceIte]
  exact ⟨original, valueSource, _, checked, Payload.discharged checked⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWrite
