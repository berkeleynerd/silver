module

public import Silver.ProtectedCurrentLibrary
public import Silver.ProtectedInitialInventory
public import Silver.ProtectedOrdinaryInventory

@[expose] public section
noncomputable section

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions Predicate PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageObjectRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Packages Packages.ProtectedObjects

variable {sources : Bundle}
  {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
  {reader cells base ambient calls result}

/-- The exact Current source supplies the public and ordinary state checks,
every protected and ordinary routine, and one final callable environment.
The protected component initializer inventory is a separate specification
consumer; this record does not replace that correspondence obligation. -/
structure PackageInventory (physical : ConditionNative.Reached.PhysicalLibrary)
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result) where
  specified : Specification.ExportSource reader (sources.prefix .packageSpecification)
    {units := sources.units} parsed.specification
  initialPrefix : Prefix
  initialLibrary : RoutineLibrary
  functions : Prefix
  library : RoutineLibrary
  actions : List Predicate.Check
  routines : List Predicate.Check
  actionSource : InitialInventory parsed specified initialPrefix initialLibrary actions
  initial : PrefixFacts parsed.sourceSuffix.routinesStart.info initialPrefix initialLibrary
  initialLocals : initialPrefix.locals = []
  routineSource : OrdinaryRuntime.Inventory physical.toPhysicalWorkers (.packed sources .packageBody)
    (PackageReaders.completionCalls (.packed sources .packageBody) length reader cells base)
    (Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) length reader cells base)
    (sources.prefix .packageSpecification) parsed.specification specified.seeds
    initialPrefix initialLibrary parsed.sourceSuffix.rows functions library routines
  ready : PrefixFacts parsed.body.info functions library
  locals : functions.locals = []
  stateRows : List (StateObject × ObjectSyntax)
  stateOrder : stateRows.map Prod.fst = parsed.sourceSuffix.objects
  stateSource : ∀ entry ∈ stateRows, entry.2.SourceAt (sources.prefix .packageBody)
    entry.1.before.globals entry.1.before.info false entry.1.object
  stateChecks : discharged (stateRows.flatMap (stateObjectObligations (sources.prefix .packageBody))) = true

/-- Recover all inventories from a single construction of the prefix and
library. No second existential library can replace any successor here. -/
theorem ParsedPackage.inventory
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (physical : ConditionNative.Reached.PhysicalLibrary) (valid : sources.Valid) :
    Nonempty (PackageInventory physical parsed) := by
  obtain ⟨specified, initialP, initialLibrary, p, library, initialSource, initial, initialLocals,
    history, ready, locals⟩ := parsed.ordinary_library physical valid
  obtain ⟨actions, actionSource⟩ := initialSource.inventory
  obtain ⟨routines, routineSource, _⟩ := history.inventory
  obtain ⟨_, stateRows, stateOrder, stateSource, stateChecks⟩ := state_objects_inventory
    (specification_prefix_valid sources valid .packageBody)
    (parsed.suffix_entry_sources valid).1.reader parsed.sourceSuffix.declarations (fun _ _ => rfl)
  exact ⟨⟨specified, initialP, initialLibrary, p, library, actions, routines, actionSource,
    initial, initialLocals, routineSource, ready, locals, stateRows, stateOrder, stateSource, stateChecks⟩⟩

namespace PackageInventory
variable {physical : ConditionNative.Reached.PhysicalLibrary}
  {parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result}

/-- Public declarations precede the protected action completions, the ordinary
state suffix and ordinary completions. Each segment retains its exact source. -/
def checks (inventory : PackageInventory physical parsed) : List Predicate.Check :=
  (specificationObligations (sources.prefix .packageSpecification) inventory.specified.rows).map Predicate.Check.path ++
    (inventory.actions ++
      ((inventory.stateRows.flatMap (stateObjectObligations (sources.prefix .packageBody))).map Predicate.Check.path ++
        inventory.routines))

private theorem path_fragment {rows : List Predicate.Obligation} (safe : discharged rows = true)
    {check : Predicate.Check} (member : check ∈ rows.map Predicate.Check.path) : check.InFragment := by
  obtain ⟨obligation, found, rfl⟩ := List.mem_map.mp member
  exact List.all_eq_true.mp safe obligation found

theorem fragment (inventory : PackageInventory physical parsed) :
    ∀ check ∈ inventory.checks, check.InFragment := by
  intro check member
  rcases List.mem_append.mp member with declaration | body
  · exact path_fragment inventory.specified.discharged declaration
  · rcases List.mem_append.mp body with action | ordinary
    · exact inventory.actionSource.fragment check action
    · exact (List.mem_append.mp ordinary).elim (path_fragment inventory.stateChecks)
        (inventory.routineSource.fragment check)

end PackageInventory
end Silver.ApplicationAdmission.Current
