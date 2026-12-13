module

public import Silver.ProtectedAliHeader
public import Silver.ProtectedAliWidths

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
open Packages.ProtectedObjects.Locking
open Driver (Job)

variable {unit : Job} {exports : Exports} {main : Bool} {g : Group}

/-- Resolve, including the final Runtime_Id fallback. The order is Main,
package root, package ordinals, local functions, local procedures and finally
the five runtime names. A long word cannot resolve even if its prefix matches. -/
def resolve (unit : Job) (item : Bytes) : Option Symbol :=
  (symbols unit).find? fun s => matchesWord item (externalName unit s)

theorem Identities.resolve {s} (names : Identities unit) (sizes : Capacities unit)
    (active : s ∈ symbols unit) :
    Ali.resolve unit (externalName unit s) = some s := by
  unfold Ali.resolve
  cases search : List.find? _ _ with
  | none =>
    exact (List.find?_eq_none.mp search s active (matches_self (sizes.widths s active))).elim
  | some a =>
    have hit := List.find?_some search
    have same : externalName unit s = externalName unit a := (of_decide_eq_true hit).2
    exact congrArg some (names.unique s active a (List.mem_of_find?_eq_some search) same).symm

theorem Identities.targets (names : Identities unit) (sizes : Capacities unit) {targets : List Symbol}
    (within : targets ⊆ symbols unit) :
    (targets.map (externalName unit)).mapM (Ali.resolve unit) = some targets := by
  induction targets with
  | nil => rfl
  | cons t rest ih =>
    rw [List.map_cons, List.mapM_cons, names.resolve sizes (within (.head _)),
      ih (fun _ member => within (.tail _ member))]
    rfl

theorem owner_active {s} (member : s ∈ owners unit main) : s ∈ symbols unit := by
  cases main <;> simp only [owners, symbols, Bool.false_eq_true, ↓reduceIte,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢ <;> grind only

/-- The Source_Edge test on a resolved package ordinal. The two
declaration-order conditions apply only to positive owners. -/
def sourceEdge (unit : Job) (who : Caller) (id : Nat) : Prop :=
  id ≤ unit.analysis.packageInfo.routines.length ∧ Direct unit.analysis.packageInfo who id ∧
    (∀ owner, who = .routine owner → unit.analysis.packageInfo.protectedRoutineCount < owner ∧ id < owner)

/-- Classification after resolution. Main-local effects have their own
runtime array. Local_Edge compares physical starts. Its accepted edges
do not write any of the receipt arrays. -/
def permitted (unit : Job) (main : Bool) : Symbol → Symbol → Prop
  | .caller who, .caller (.routine id) => sourceEdge unit who id
  | .caller _, .runtime _ | .proc _, .runtime _ => True
  | .caller .main, .fn _ | .caller .main, .proc _ => main = true
  | .fn owner, .fn id => main = true ∧ fnStart unit id < fnStart unit owner
  | .proc owner, .fn id => main = true ∧ fnStart unit id < procStart unit owner
  | .proc owner, .proc id => main = true ∧ procStart unit id < procStart unit owner
  | _, _ => False

def callFree (unit : Job) : Symbol → Prop
  | .root => True
  | .caller (.routine id) => id ≤ unit.analysis.packageInfo.protectedRoutineCount
  | _ => False

theorem DirectSet.permitted (row : DirectSet unit main g) (member : g ∈ exports.groups)
    (bound : Receipt.SourceBound unit.analysis exports.receipt) :
    ∀ target ∈ g.targets, Ali.permitted unit main g.owner target := by
  intro target active
  have site := row.sites target active
  generalize owner : g.owner = s at site ⊢
  cases site with
  | @packageCall who id =>
    exact bound.calls who id ((exports.call_iff who id).mpr ⟨g, member, owner, active⟩)
  | runtime | localRuntime => exact True.intro
  | mainFunction selected | mainProcedure selected => exact selected
  | functionCall selected earlier | procedureFunction selected earlier | procedureCall selected earlier =>
    exact ⟨selected, earlier⟩

/-- The empty-count test is derived, including unused protected operations.
It is not an assumption that the producer has already passed that test. -/
theorem DirectSet.zero (row : DirectSet unit main g) (member : g ∈ exports.groups)
    (bound : Receipt.SourceBound unit.analysis exports.receipt) (free : callFree unit g.owner) :
    g.targets.length = 0 := by
  cases targets : g.targets with
  | nil => rfl
  | cons t rest =>
    have has : t ∈ g.targets := targets ▸ List.mem_cons_self
    have site := row.sites t has
    generalize owner : g.owner = s at site free
    exfalso
    cases site with
    | @packageCall who id =>
      have edge := bound.calls who id ((exports.call_iff who id).mpr ⟨g, member, owner, has⟩)
      cases who with
      | main => exact free
      | routine caller => exact Nat.not_lt_of_ge free (edge.2.2 caller rfl).1
    | @runtime who op =>
      have runtime := bound.runtime.1 who op ((exports.runtime_iff who op).mpr ⟨g, member, owner, has⟩)
      cases who with
      | main => exact free
      | routine caller => exact Nat.not_lt_of_ge free runtime.1
    | localRuntime | mainFunction | mainProcedure | functionCall | procedureFunction | procedureCall =>
      exact free

theorem DirectSet.representative (row : DirectSet unit main g) (member : g ∈ exports.groups)
    (sizes : Capacities unit) (source : LockSource unit exports) {id} (mark : g.locking = some id) :
    ∃ who, g.owner = .caller who ∧ holds unit.analysis.packageInfo (.routine id) = true ∧
      sourceEdge unit who id := by
  obtain ⟨⟨who, owner⟩, _, action⟩ := row.locking.represents id mark
  have edge := source who id ((exports.lockTarget_iff who id).mpr ⟨g, member, owner, mark⟩)
  obtain ⟨_, active, free, earlier⟩ := direct_invariant sizes.complete edge
  rw [PackageBindings.completeMetadata_count sizes.complete] at active
  refine ⟨who, owner, action, active, edge, ?_⟩
  rintro caller rfl
  refine ⟨?_, earlier caller rfl⟩
  exact Nat.lt_of_not_ge (fun inside =>
    Bool.noConfusion (free.symm.trans (decide_eq_true (And.intro edge.1 inside))))

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
