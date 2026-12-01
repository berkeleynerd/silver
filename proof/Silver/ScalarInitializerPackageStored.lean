module

public import Silver.ScalarInitializerPackageFlags
public import Silver.ScalarInitializerStoredOperandReading
public import Silver.ApplicationPackageRoutineInitialization

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageStored
open Occurrence Predicate Packages ApplicationPackageFrameLayout ApplicationPackageInitializers
open PackageFlags

/-- Routine locals use source-byte identities, while native readers use compact
table slots. These relations retain the current captured bounds and the flags
consulted by a nested call or condition at this declaration, before body widening. -/
structure Stored (bound : Nat) (info : PackageBindings.Metadata) (ctx : EntryContext)
    (native : ParseContext) (before : Facts) : Prop where
  arrays : native.arrayNames = []
  declarations : native.declarationCount = native.scalarNames.length
  arguments : native.hasArguments = ctx.hasArguments
  texts : native.names.shape = before.texts.shape
  ranges : ScalarRangeRows info ⟨ctx.globalRanges, before.captured⟩ native.scalarNames
  rangesBound : LocalRangesBound bound ⟨ctx.globalRanges, before.captured⟩
  staticRows : Rows info .integer scalarReference (·.isStatic) ctx.globals.static before.scalars.static native.scalarNames
  staticBound : Bounded bound before.scalars.static
  refinableRows : Rows info .integer scalarReference refinable ctx.globals.refinable before.scalars.refinable native.scalarNames
  refinableBound : Bounded bound before.scalars.refinable
  initializedRows : Rows info .boolean booleanReference (fun _ => true)
    ctx.globalBooleans.initialized before.booleans.initialized native.booleanNames
  initializedBound : Bounded bound before.booleans.initialized
  mutableRows : Rows info .boolean booleanReference (·.mutable)
    ctx.globalBooleans.mutable before.booleans.mutable native.booleanNames
  mutableBound : Bounded bound before.booleans.mutable

theorem Stored.reader {bound info ctx native before} (stored : Stored bound info ctx native before)
    (s : Scope) (addresses : s.layout = layout bound info native) :
    OperandReading.SameReader (callerAt native) (s.caller ctx before) := by
  refine ⟨stored.arguments, stored.texts, ?_, ?_, ?_⟩
  · have initialized := boolean_initialized stored.initializedRows stored.initializedBound
    have mutable := boolean_mutable stored.mutableRows stored.mutableBound
    change ArrayBindings.booleanAnalysis native.arrayNames (BooleanBindings.analysis native.booleanNames) = _
    rw [stored.arrays]
    change (BooleanBindings.analysis native.booleanNames) = _
    change (BooleanBindings.analysis native.booleanNames) =
      ⟨viewField s.layout.booleans ctx.globalBooleans.initialized before.booleans.initialized,
        viewField s.layout.booleans ctx.globalBooleans.mutable before.booleans.mutable⟩
    rw [addresses, initialized, mutable]
  · change ScalarMetadata.staticness native.scalarNames = _
    have same := scalar_static stored.staticRows stored.staticBound
    simpa only [Scope.caller, addresses] using same.symm
  · have same := scalar_refinable stored.refinableRows stored.refinableBound
    change (ParseContext.analysis native).refinable = _
    rw [ParseContext.analysis, stored.arrays]
    change ScalarMetadata.refinable native.scalarNames native.declarationCount = _
    rw [stored.declarations]
    simpa only [Scope.caller, addresses] using same.symm

/-- The initializer flow views current local snapshots, not the widened body
domains. Inactive compact slots have no stored source-local interval. -/
theorem Stored.flow {bound info ctx native before} (stored : Stored bound info ctx native before)
    (s : Scope) (addresses : s.layout = layout bound info native) :
    s.flow ctx before = ⟨ctx.path, ScalarExpression.ranges native.scalarNames⟩ := by
  unfold Scope.flow
  rw [addresses, stored.ranges.view_eq stored.rangesBound]

/-- Native Hide_Outer retains rows. Semantic source-local cells need no
renumbering, so every retained table keeps its reader facts. -/
theorem Stored.retain {bound info ctx native before} (stored : Stored bound info ctx native before)
    (next : ParseContext) (arrays : next.arrayNames = [])
    (declarations : next.declarationCount = next.scalarNames.length)
    (arguments : next.hasArguments = native.hasArguments) (texts : next.names.shape = native.names.shape)
    (scalars : next.scalarNames.Sublist native.scalarNames) (bits : next.booleanNames.Sublist native.booleanNames) :
    Stored bound info ctx next before :=
  ⟨arrays, declarations, arguments.trans stored.arguments, texts.trans stored.texts,
    stored.ranges.retain scalars, stored.rangesBound,
    stored.staticRows.retain scalars, stored.staticBound,
    stored.refinableRows.retain scalars, stored.refinableBound,
    stored.initializedRows.retain bits, stored.initializedBound,
    stored.mutableRows.retain bits, stored.mutableBound⟩

end Silver.ScalarFunctions.Initializers.PackageStored
