module

public import Silver.PackageBindings
public import Silver.PredicateProcedureCallAdmission

@[expose] public section

/-! Native application scanner values shared by calls and statement bodies.
The existing BodyScan representation stores the Ada Count discriminant in its
flow count. Application values preserve that same count, without imposing any
extra source, metadata or safety condition on the represented native fields.
Fixed-capacity effect arrays retain their complete bit domain. -/
namespace Silver.ApplicationPackages

structure ApplicationScan where
  scan : Predicate.BodyScan
  allowProcedureCalls : Bool := true
  reads : PackageBindings.StateSet := PackageBindings.emptyStateSet
  writes : PackageBindings.StateSet := PackageBindings.emptyStateSet
  watchedObject : Bool := false
  queriesValidity : Bool := false
  directCallees : PackageBindings.RoutineSet := PackageBindings.emptyRoutineSet
  acquiresProtected : Bool := false
  deriving DecidableEq, Repr

/-- The native Completed_Effects reads the complete declaration scan. The
validity observation in a nested expression belongs to its owner even when
the containing source arm is unreachable. -/
def ApplicationScan.completedEffects (value : ApplicationScan) : ProcedureBindings.EffectSummary :=
  let direct := value.scan.directUses.withValidityQuery value.queriesValidity
  { directUses := direct
    transitiveUses := direct.union value.scan.calledUses
    outputOnInvalid := value.scan.outputOnInvalid
    rejectsInvalid := !value.scan.facts.path.invalidReachable || value.scan.facts.path.invalidRejected }

def ApplicationScan.count (value : ApplicationScan) : Nat := value.scan.count

/-- Application_Of copies the complete incoming Body_Scan, including its masks. -/
def applicationOfWithEffects (scan : Predicate.BodyScan) (reads writes : PackageBindings.StateSet) : ApplicationScan :=
  {scan, reads, writes}

/-- The initial Body_Of scan uses its two default empty state sets. -/
def applicationOf (scan : Predicate.BodyScan) : ApplicationScan :=
  applicationOfWithEffects scan PackageBindings.emptyStateSet PackageBindings.emptyStateSet

def invalidApplication (value : ApplicationScan) : ApplicationScan :=
  {value with
    scan := Predicate.invalidBody value.scan
    reads := PackageBindings.emptyStateSet
    writes := PackageBindings.emptyStateSet
    watchedObject := false
    queriesValidity := false
    directCallees := PackageBindings.emptyRoutineSet}

structure PackageActual where
  first : Nat := 0
  after : Nat := 0
  target : Predicate.ProcedureActualResult := Predicate.invalidProcedureActual
  reads : PackageBindings.StateSet := PackageBindings.emptyStateSet
  writtenState : Nat := 0
  deriving DecidableEq, Repr

structure ApplicationCall where
  value : Predicate.CallResult := Predicate.invalidCall
  result : ApplicationScan
  deriving DecidableEq, Repr

def ApplicationCall.count (value : ApplicationCall) : Nat := value.result.count

@[simp] theorem applicationOf_count (scan : Predicate.BodyScan) :
    (applicationOf scan).count = scan.count := rfl

@[simp] theorem invalidApplication_count (value : ApplicationScan) :
    (invalidApplication value).count = value.count := rfl

@[simp] theorem invalidApplication_calls (value : ApplicationScan) :
    (invalidApplication value).allowProcedureCalls = value.allowProcedureCalls := rfl

@[simp] theorem invalidApplication_reads (value : ApplicationScan) :
    (invalidApplication value).reads = PackageBindings.emptyStateSet := rfl

@[simp] theorem invalidApplication_writes (value : ApplicationScan) :
    (invalidApplication value).writes = PackageBindings.emptyStateSet := rfl

@[simp] theorem invalidApplication_position (value : ApplicationScan) :
    (invalidApplication value).scan.position = 0 := rfl

end Silver.ApplicationPackages
