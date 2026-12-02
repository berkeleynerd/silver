module

public import Silver.ScalarInitializerHeaderPhysicalSite
public import Silver.ScalarInitializerFlatExecution
public import Silver.ScalarOutputCharacterSuffix

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarExpression ScalarExpression.Native OutputReader NativeText

/-- A failed token probe passes zero to the enclosing reader. This is a legal
Ada cursor even though it does not denote a source byte in any packed unit. -/
theorem integer_zero (lib : PhysicalLibrary) (a : Workers.Inputs) (f : ActiveFlow)
    (valid : a.valid) (flow : Predicate.Native.ValidFlow a.context f) :
    lib.integerAt a f 0 = fullInvalid := by
  have physical := FlatReader.physical_read lib.integer lib.user valid.1 valid.2.1.arrays
    (lib.contracts.cursor a f valid flow) (lib.equations.integer a f valid flow)
    (lib.contracts.integer a f valid flow) (lib.contracts.loops a f valid flow)
    (p := 0) (Nat.zero_le _) true a.policy.mode
  exact physical.trans (by rfl)

theorem condition_zero (lib : PhysicalLibrary) (a : Workers.Inputs) (f : ActiveFlow)
    (valid : a.valid) (flow : Predicate.Native.ValidFlow a.context f) :
    lib.out.read .condition a 0 f f.count = ConditionNative.invalid f := by
  have legal : a.outputDomain 0 f f.count := ⟨valid, Nat.zero_le _, flow, rfl⟩
  have model := (lib.contracts.condition.read .condition a 0 f f.count legal).2.2.2.1
  have head := lib.equations.relation (.single a.text) a 0 f rfl legal
  have stopped : lib.models.read .relation a.frame 0 f = ConditionNative.invalid f := head.trans (by rfl)
  rw [model, (lib.equations.chain a).condition 0 f legal, ConditionBody.eval, stopped]
  rfl

theorem string_zero (lib : PhysicalLibrary) (a : Workers.Inputs) (f : ActiveFlow)
    (valid : a.valid) (flow : Predicate.Native.ValidFlow a.context f) :
    (lib.strings a f).expression 0 = NativeText.invalid := by
  have body := lib.equations.text a f valid flow
  rw [body.expression 0 (Nat.zero_le _),
    body.tail _ ⟨WorkerSource.seed_valid a.text 0 (Nat.zero_le _), ScalarReadEffects.noReads_canonical⟩]
  rfl

/-- The actual String call evaluates Expression_At with the same physical
Integer reader at every reached Image or index. Its full return is passed to
ordinary output and assignment, including on a failed token or operand. -/
theorem string_call (lib : PhysicalLibrary) (file : OriginalFile) (ctx : Predicate.Native.Context)
    (cells : ArrayBindings.InitializerCells.Storage) (catalog : Visibility.Catalog) (policy : NativeInput.Policy)
    (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes)
    (valid : (⟨file.prefixBytes, ctx, cells, catalog, policy⟩ : Workers.Inputs).valid)
    (flow : Predicate.Native.ValidFlow ctx facts)
    (reads : ∀ q, file.first ≤ q → q ≤ file.prefixBytes.length + 1 →
      ReaderCallsAt lib.toPhysicalWorkers file ⟨file.prefixBytes, ctx, cells, catalog, policy⟩ facts q
        (NativeInput.callsAt file ctx.model catalog policy facts model bodies lengths))
    (p : Nat) (start : p = 0 ∨ file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    (lib.strings ⟨file.prefixBytes, ctx, cells, catalog, policy⟩ facts).expression p =
      ValueAtom.readInFlow file ctx.model catalog policy facts model bodies lengths p := by
  let inputs : Workers.Inputs := ⟨file.prefixBytes, ctx, cells, catalog, policy⟩
  obtain rfl | first := start
  · rw [string_zero lib inputs facts valid flow, ValueAtom.readInFlow, NativeText.expression, NativeText.tail]
    rfl
  · let original := NativeInput.callsAt file ctx.model catalog policy facts model bodies lengths
    have suffix : IntegerSuffix file.prefixBytes p (lib.integerAt inputs facts) original.integer :=
      fun q after limit => (reads q (Nat.le_trans first after) limit).1
    have advances : IntegerAdvances file.prefixBytes p original.integer :=
      integer_result_advances ⟨ctx.model, catalog, policy.watch⟩
        ((reachedSource file ctx.model catalog policy.mask model bodies lengths).integer policy.mode facts) bodies (model facts) p
    apply (lib.equations.text inputs facts valid flow).expression_suffix (lib.contracts.text inputs facts valid flow) p bound
    intro q past _
    exact ValueAtom.read_suffix file.prefixBytes ctx.model q p _ original.integer past suffix advances

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
