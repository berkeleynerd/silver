module

public import Silver.ApplicationPackageTypes
public import Silver.PathNativeModel

@[expose] public section

namespace Silver.Predicate.ProcedureCallNative.BodyEquality

/-- Retain dormant native path bounds as well as every constrained vector cell.
Using ActiveFlow here would lose Lower/Upper when Valid_Reachable is false. -/
structure RawFlow where
  path : PathFacts.Native.Context
  values : List Integer.Interval
  deriving DecidableEq

def RawFlow.count (flow : RawFlow) : Nat := flow.values.length
def RawFlow.project (flow : RawFlow) : ActiveFlow := ⟨flow.path.model, flow.values⟩

/-- The packed Ada array has one Boolean cell for each Packages.State_Index.
Index i in this vector represents Ada index i + 1, including unused state slots. -/
abbrev StateCells := Vector Bool PackageBindings.maxStates

theorem state_cell (cells : StateCells) (i : Fin PackageBindings.maxStates) :
    PackageBindings.StateSet.get cells.toList (i.val + 1) = cells.get i := by
  have bound : i.val < cells.toList.length := by simp
  simp only [PackageBindings.StateSet.get, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem bound, Option.getD_some, Vector.getElem_toList]
  rfl

/-- The packed Ada routine array retains every Packages.Routine_Index cell,
including slots beyond the current routine count. Vector index i is Ada i + 1. -/
abbrev RoutineCells := Vector Bool PackageBindings.maxRoutines

theorem routine_cell (cells : RoutineCells) (i : Fin PackageBindings.maxRoutines) :
    PackageBindings.RoutineSet.get cells.toList (i.val + 1) = cells.get i := by
  have bound : i.val < cells.toList.length := by simp
  simp only [PackageBindings.RoutineSet.get, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem bound, Option.getD_some, Vector.getElem_toList]
  rfl

structure RawBody where
  position : Nat
  target : Nat
  capacity : Nat
  facts : RawFlow
  assigned : Bool
  output : Bool
  reads : StateCells
  writes : StateCells
  watchedObject : Bool := false
  queriesValidity : Bool := false
  directCallees : RoutineCells
  directUses : Names.OperationSet := {}
  calledUses : Names.OperationSet := {}
  outputOnInvalid : Bool := false
  deriving DecidableEq

def RawBody.count (body : RawBody) : Nat := body.facts.count
def RawBody.project (body : RawBody) : BodyScan :=
  ⟨body.position, body.target, body.capacity, body.facts.project, body.assigned, body.output,
    body.directUses, body.calledUses, body.outputOnInvalid⟩

def RawBody.application (body : RawBody) (allowProcedureCalls : Bool) : ApplicationPackages.ApplicationScan :=
  {ApplicationPackages.applicationOfWithEffects body.project body.reads.toList body.writes.toList with
    allowProcedureCalls, watchedObject := body.watchedObject, queriesValidity := body.queriesValidity,
    directCallees := body.directCallees.toList}

theorem application_bits (body : RawBody) (allowProcedureCalls : Bool) (i : Fin PackageBindings.maxStates) :
    PackageBindings.StateSet.get (body.application allowProcedureCalls).reads (i.val + 1) = body.reads.get i ∧
    PackageBindings.StateSet.get (body.application allowProcedureCalls).writes (i.val + 1) = body.writes.get i :=
  ⟨state_cell body.reads i, state_cell body.writes i⟩

theorem application_callee_bits (body : RawBody) (allowProcedureCalls : Bool)
    (i : Fin PackageBindings.maxRoutines) :
    PackageBindings.RoutineSet.get (body.application allowProcedureCalls).directCallees (i.val + 1) =
      body.directCallees.get i :=
  routine_cell body.directCallees i

/-- These are the component defaults of the physical Body_Scan record. -/
def emptyCells : StateCells := Vector.replicate PackageBindings.maxStates false
def emptyRoutineCells : RoutineCells := Vector.replicate PackageBindings.maxRoutines false

theorem application_of_defaults (body : RawBody) :
    ({body with
      reads := emptyCells, writes := emptyCells, watchedObject := false,
      queriesValidity := false, directCallees := emptyRoutineCells} : RawBody).application true =
      ApplicationPackages.applicationOf body.project := rfl

/-- Invalid_Body copies the complete flow vector, clears the raw path, and
clears the complete read effect and fixed write set for every incoming scan. -/
def RawBody.invalid (body : RawBody) : RawBody :=
  ⟨0, 0, 0, {body.facts with path := PathFacts.Native.empty}, false, false, emptyCells, emptyCells,
    false, false, emptyRoutineCells, {}, {}, false⟩

theorem application_invalid (body : RawBody) (allowProcedureCalls : Bool) :
    body.invalid.application allowProcedureCalls = ApplicationPackages.invalidApplication (body.application allowProcedureCalls) := rfl

theorem projected_count (body : RawBody) : body.project.count = body.count := rfl

end Silver.Predicate.ProcedureCallNative.BodyEquality
