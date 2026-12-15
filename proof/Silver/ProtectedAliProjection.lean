module

public import Silver.ProtectedAliUnit

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
open Driver (Job)
open Packages.ProtectedObjects.Locking

/-- Four distinct destinations of the native Boolean assignments. A caller's
locking bit has no target index. Direct calls to Main locals update no bit. -/
inductive Column | calls | locks | runtime | localRuntime

abbrev Column.Index : Column → Type
  | .calls => Caller × Nat
  | .locks => Caller
  | .runtime => Caller × Names.Operation
  | .localRuntime => Nat × Names.Operation

def Column.key : (c : Column) → c.Index → Symbol × Option Symbol
  | .calls, (caller, id) => (.caller caller, some (.caller (.routine id)))
  | .locks, caller => (.caller caller, none)
  | .runtime, (caller, op) => (.caller caller, some (.runtime op))
  | .localRuntime, (id, op) => (.proc id, some (.runtime op))

def Graph.bit (s : Graph) (owner : Symbol) : Option Symbol → Bool
  | none => decide (owner ∈ s.locks)
  | some target => s.direct.any fun row => decide (row.1 = owner ∧ target ∈ row.2)

def Graph.cell (s : Graph) (c : Column) (i : c.Index) : Bool :=
  s.bit (c.key i).1 (c.key i).2

/-- A successful row writes True for its resolved targets, preserving all
previously set bits. The single-target case is the assignment in the loop. -/
theorem Graph.add_bit (s : Graph) (owner : Symbol) (targets : List Symbol) (who : Symbol)
    (key : Option Symbol) :
    (s.add owner targets).bit who key =
      (s.bit who key || match key with
        | some t => decide (owner = who ∧ t ∈ targets)
        | none => false) := by
  cases key with
  | none => rw [Bool.or_false]; rfl
  | some => simp [bit, add]

theorem Graph.lock_bit (s : Graph) (owner who : Symbol) (key : Option Symbol) :
    (s.lock owner).bit who key = (s.bit who key || decide (key = none ∧ who = owner)) := by
  cases key <;> simp [bit, lock]

def Graph.receipt (s : Graph) : Receipt :=
  ⟨false, (fun who id => s.cell .calls (who, id)), s.cell .locks,
    (fun who op => s.cell .runtime (who, op)), (fun id op => s.cell .localRuntime (id, op)),
    false, false⟩

def Graph.join (a b : Graph) : Graph :=
  {direct := a.direct ++ b.direct, locks := a.locks ++ b.locks}

/-- The second Read_Unit retains all four arrays from the first. -/
theorem Graph.join_cell (a b : Graph) (c : Column) (i : c.Index) :
    (a.join b).cell c i = (a.cell c i || b.cell c i) := by
  unfold cell
  cases (c.key i).2 <;> apply Bool.eq_iff_iff.mpr <;> simp [bit, join]

private theorem bit_target (e : Exports) (who target : Symbol) :
    (prefixGraph e.groups).bit who (some target) = e.target who target := by
  simp [prefixGraph, Graph.bit, Exports.target, List.any_map, Function.comp_def]

theorem projected (e : Exports) : (prefixGraph e.groups).receipt = e.receipt := by
  have lock (who : Caller) : (prefixGraph e.groups).bit (.caller who) none = e.locks who := by
    apply Bool.eq_iff_iff.mpr
    rw [Graph.bit, decide_eq_true_eq, prefix_lock]
    exact (e.lock_iff who).symm
  rw [Graph.receipt, Exports.receipt, Receipt.mk.injEq]
  exact ⟨rfl, funext fun who => funext fun id => bit_target e (.caller who) (.caller (.routine id)),
    funext lock, funext fun who => funext fun op => bit_target e (.caller who) (.runtime op),
    funext fun id => funext fun op => bit_target e (.proc id) (.runtime op), rfl, rfl⟩

theorem joined (e : Exports) :
    (finishedGraph e.main).join (finishedGraph e.packageUnit) = prefixGraph e.groups := by
  simp only [Graph.join, finishedGraph, prefixGraph, Exports.groups, List.map_append, List.filterMap_append]

variable {unit : Job} {files : Files} {exports : Exports}

theorem separate_owners {s : Symbol} (packageOwner : s ∈ owners unit false) :
    s ∉ owners unit true := by
  intro mainOwner
  simp only [owners, packages, locals, ordinals, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.mem_append, List.mem_map] at packageOwner mainOwner
  grind only

theorem Format.separate (fmt : Format unit files exports) (owner : Symbol)
    (active : owner ∈ owners unit false) : owner ∉ (finishedGraph exports.main).locks := by
  intro repeated
  obtain ⟨g, present, same, _⟩ := prefix_lock.mp repeated
  exact separate_owners active (same ▸ (fmt.main.inventory.rows g present).owner)

structure Result where
  mainGood : Bool
  packageGood : Bool
  mainHash : Bytes
  packageHash : Bytes
  mainRelease : Bytes
  packageRelease : Bytes
  receipt : Receipt

/-- The two reads in Assess over the selected, stable files. The projection
ends before the checksum and release comparisons, retained-direct-call guard and model
reader. No claim is made here about rejected or damaged producer formats. -/
def readUnits (unit : Job) (files : Files) : Result :=
  let m := readUnit unit true [] files.main files.mainPhaseOne
  if m.good then
    let p := readUnit unit false m.graph.locks files.packageFinal files.packagePhaseOne
    ⟨m.good, p.good, m.checksum, p.checksum, m.release, p.release, (m.graph.join p.graph).receipt⟩
  else ⟨false, false, m.checksum, [], m.release, [], m.graph.receipt⟩

theorem readUnits_exact (fmt : Format unit files exports)
    (bound : Receipt.SourceBound unit.analysis exports.receipt) (sizes : Capacities unit)
    (source : LockSource unit exports) :
    readUnits unit files = ⟨true, true, exports.main.hash, exports.packageUnit.hash,
      exports.main.release, exports.packageUnit.release, exports.receipt⟩ := by
  have m := fmt.main.readUnit fmt.names sizes bound source (fun _ h => List.mem_append_left _ h)
    (prior := []) (by simp)
  have p := fmt.packageUnit.readUnit fmt.names sizes bound source (fun _ h => List.mem_append_right _ h)
    fmt.separate
  simp only [readUnits, m, ↓reduceIte, p, joined, projected]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
