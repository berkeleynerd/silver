module

public import Silver.ScalarWorkerDeclarationOperands
public import Silver.ScalarInitializerMainOperands

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached

/-- The aggregate reads all its operands from the incoming state, while its
result pool accumulates the written component values. The original grammar
supplies the extent of each reached component, including failed suffixes. -/
theorem arrayDeclaration {lib file state} {before : Facts} {ctx scope g catalog arguments accepted}
    (h : Operands lib file state before.cells catalog)
    (stored : StoredPrefix file ctx state before)
    (original : NativeObjects.At (PhysicalText.objectReaders file) file state before ctx scope g catalog arguments accepted)
    (entered : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1) :
    PhysicalArrayHeaders.object (integer lib.toPhysicalWorkers state) (conditionModel lib.toPhysicalWorkers state)
        file.prefixBytes state before.cells arguments catalog =
      PhysicalArrayHeaders.object (CatalogOperands.integer file) (CatalogOperands.condition file)
        file.prefixBytes state before.cells arguments catalog := by
  let p := arrayDeclarationParts file.prefixBytes state
  have named : p.after ≤ file.prefixBytes.length + 1 := Expressions.model_name_valid _ _
  have count := stored.scalars.count
  rw [PhysicalArrayHeaders.object_eq _ _ _ _ _ _ _ count, PhysicalArrayHeaders.object_eq _ _ _ _ _ _ _ count]
  refine Eq.trans (NativeArrayReads.source file arguments state before ctx scope g catalog ?_ ?_)
    (NativeArrayReads.source file arguments state before ctx scope g catalog original.arrayInteger original.arrayBoolean).symm
  · dsimp only
    intro ready positive q past last
    have first := arrayComponentsFirst_extent bound stored.arrays.environment.1.1 stored.subtypes (Or.inl ready) positive
    have pos := Nat.le_trans entered (Nat.le_trans (Nat.le_of_lt first.1) past)
    have result := integerAt h p.first p.after q named (Or.inr pos) last
    exact (congrArg (fun v : ScalarExpression.Native.FullResult =>
      (⟨v.after, v.bounds, v.isStatic⟩ : NativeInteger.Operand)) result).trans
      (original.arrayInteger ready positive q past last)
  · dsimp only
    intro ready positive q past last
    have first := arrayComponentsFirst_extent bound stored.arrays.environment.1.1 stored.subtypes (Or.inr ready) positive
    have pos := Nat.le_trans entered (Nat.le_trans (Nat.le_of_lt first.1) past)
    have result := booleanAt h p.first p.after q named pos last
    exact (congrArg (fun v : ConditionResult × ScalarReadEffects.ReadEffect => v.1.after) result).trans
      (original.arrayBoolean ready positive q past last)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
