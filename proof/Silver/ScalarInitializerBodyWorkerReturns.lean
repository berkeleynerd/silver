module

public import Silver.ScalarInitializerPhysicalBodySite
public import Silver.ScalarControlOriginalLoop
public import Silver.PredicateLoopFlowValidity

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ControlNative

/-- The interval and branch flows from the catalogue reader have the native
return types because they are the very records returned by the physical workers. -/
theorem ReaderCallsAt.validReturns {file : OriginalFile} {args : Workers.Inputs} {f p source}
    (lib : PhysicalLibrary) (read : ReaderCallsAt lib.toPhysicalWorkers file args f p source)
    (allowed : args.outputDomain p f f.count) :
    (source.integer p).bounds.Bounded ∧ Predicate.Native.ValidFlow args.context (source.boolean p).1.whenTrue ∧
      Predicate.Native.ValidFlow args.context (source.boolean p).1.whenFalse := by
  have integer := (lib.contracts.integer args f allowed.1 allowed.2.2.1 args.policy.mode).integer p true allowed.2.1
  have agree := congrArg Prod.fst read.2.1
  change (lib.out.read .condition args p f f.count).value = (source.boolean p).1 at agree
  rw [← read.1, ← agree]
  exact ⟨integer.1.1.2.1, (lib.contracts.condition.read .condition args p f f.count allowed).2.1⟩

attribute [local irreducible] NativeInput.callsAt

/-- Rebinding the original lookup table to the corresponding checked
declarations preserves the complete branches and both Integer endpoints. -/
theorem BodyReaders.returned {file : OriginalFile} {c catalog f bodies}
    (lib : PhysicalLibrary) (reads : BodyReaders lib.toPhysicalWorkers file c catalog f)
    (domain : BodyDomain file c catalog f) (declared : SameDeclarations (CatalogDeclarations.lookup catalog c.model.arrayTypes) bodies)
    (policy : NativeInput.Policy) (mask : (⟨policy.mask.first, policy.mask.after⟩ : Named.NameState).Valid file.prefixBytes)
    (watch : ScalarReadEffects.WatchedObject.Typed policy.watch) (p : Nat) (first : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    let source := NativeInput.callsAt file c.model catalog policy f c.model.flow bodies (initializerLengths file.prefixBytes c.model)
    (source.integer p).bounds.Bounded ∧ Predicate.Native.ValidFlow c (source.boolean p).1.whenTrue ∧
      Predicate.Native.ValidFlow c (source.boolean p).1.whenFalse := by
  dsimp only
  rw [← NativeInput.callsAt_declarations file c.model catalog policy f c.model.flow (initializerLengths file.prefixBytes c.model) declared]
  exact ReaderCallsAt.validReturns lib (reads policy mask watch p first bound) (domain policy mask watch p bound)

end Silver.ScalarFunctions.Initializers.MainPhysical
