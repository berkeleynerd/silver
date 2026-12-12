module

public import Silver.ProtectedEnvironmentTraversal

@[expose] public section

namespace Silver.Packages.ProtectedObjects.EnvironmentTrace
open PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ExpressionFunctions Statements

/-- The actual calls of this block have a typed entry in this environment.
The edge always belongs to the immediate caller, even inside a loop. -/
inductive Reached (p : Prefix) (lib : RoutineLibrary) (schema : StateSchema)
    (limit : Nat) (info : Metadata) (caller : Locking.Caller) : Visit → Prop
  | getter {id before args value} {f : PackageFunction}
      (edge : Locking.Direct info caller id) (positive : 0 < id) (protectedSlot : id ≤ limit)
      (fits : schema.Fits before) (found : p.routines[id - 1]? = some (some f))
      (typed : ArgumentsFit f.signature.formals args) (ran : f.run before args = some value) :
      Reached p lib schema limit info caller (.getter id before args value)
  | procedure {id before args world} {observed : Observation} {entry : ProcedureEntry}
      (edge : Locking.Direct info caller id) (fits : schema.Fits before)
      (found : lib.procedureAt id = some entry) (permitted : ScalarProcedures.World.Fits world)
      (typed : ArgumentsFit (ScalarProcedures.inputTypes entry.signature.formals) args)
      (ran : entry.run world before args = some (observed.store, observed.returned)) :
      Reached p lib schema limit info caller (.procedure id before args world observed)

private theorem each_iteration {layout index project}
    {traced : Runtime → Runtime → List Visit → Prop} {P : Visit → Prop}
    {state values out events}
    (history : Loops.Iterations layout index project traced state values out events)
    (each : ∀ {s t visits}, traced s t visits → ∀ v ∈ visits, P v) :
    ∀ v ∈ events, P v := by
  induction history with
  | nil => simp
  | cons step _ ih =>
    intro v member
    exact (List.mem_append.mp member).elim (each step v) (ih v)

private theorem each_visit {ctx env layout index header state out events}
    {traced : Runtime → Runtime → List Visit → Prop} {P : Visit → Prop}
    (steps : Loops.Header.Visits ctx env layout index traced state out events header)
    (each : ∀ {s t visits}, traced s t visits → ∀ v ∈ visits, P v) :
    ∀ v ∈ events, P v := by
  cases header with
  | counted =>
    obtain ⟨_, _, _, _, iterations⟩ := steps
    exact each_iteration iterations each
  | range | array => exact each_iteration steps each

theorem Order.reached {file catalog env layout schema info caller code ctx state out events}
    (order : Order file catalog env layout schema info caller code ctx state out events) :
    ∀ v ∈ events, Reached env.functions env.library schema catalog.library.protectedRoutineCount info caller v := by
  induction code generalizing ctx state out events with
  | empty =>
    rw [Order] at order
    simp only [order.2, List.not_mem_nil, false_implies, implies_true]
  | basic item rest ih =>
    rw [Order] at order
    obtain ⟨_, _, _, head, later, rfl⟩ := order
    intro v member
    rcases List.mem_append.mp member with first | last
    · cases head with
      | ordinary => contradiction
      | getter _ _ edge positive action callee fits evaluated _ _ =>
        cases List.mem_singleton.mp first
        obtain ⟨_, found, typed, ran⟩ := evaluated.getter callee positive
        exact .getter edge positive action fits found typed ran
    · exact ih later v last
  | procedure call rest ih =>
    rw [Order] at order
    obtain ⟨_, _, _, head, edge, _, later, rfl⟩ := order
    intro v member
    rcases List.mem_append.mp member with first | last
    · cases head with
      | localCall => contradiction
      | libraryCall _ found fits permitted typed invoked _ =>
        cases List.mem_singleton.mp first
        exact .procedure edge fits found permitted typed invoked
    · exact ih later v last
  | conditional arm yes no rest left right tail =>
    rw [Order] at order
    obtain ⟨truth, _, _, _, _, branch, later, rfl⟩ := order
    intro v member
    rcases List.mem_append.mp member with first | last
    · cases truth
      · exact right branch v first
      · exact left branch v first
    · exact tail later v last
  | iteration inner index header body rest inside tail =>
    rw [Order] at order
    obtain ⟨_, _, _, steps, later, rfl⟩ := order
    intro v member
    rcases List.mem_append.mp member with first | last
    · exact each_visit steps (fun observed => inside observed) v first
    · exact tail later v last

end Silver.Packages.ProtectedObjects.EnvironmentTrace
