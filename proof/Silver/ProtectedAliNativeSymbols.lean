module

public import Silver.ProtectedAliNativeWords

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open PackageBindings

/-! A resolved symbol occupies one of the disjoint numeric intervals
declared by the reader. The inverse computes exactly the projections
performed on indexed reads and writes. The Unknown sentinel, empty
tables, and inactive table suffixes are not additional owners. -/

def root : Fragment Nat := ⟨driver_chars% "Packages.Max_Routines + 1", maxRoutines + 1⟩
def functions : Fragment Nat := ⟨driver_chars% "Package_Root", root.run⟩
def procedures : Fragment Nat :=
  ⟨driver_chars% "Function_Base + Functions.Max_Functions", functions.run + FunctionBindings.maxFunctions⟩
def runtime : Fragment Nat :=
  ⟨driver_chars% "Procedure_Base + Procedures.Max_Procedures", procedures.run + ProcedureBindings.maxProcedures⟩

def opPosition : Names.Operation → Nat
  | .output => 0
  | .partialOutput => 1
  | .argument => 2
  | .validity => 3
  | .reject => 4

def operation : Nat → Option Names.Operation
  | 0 => some .output
  | 1 => some .partialOutput
  | 2 => some .argument
  | 3 => some .validity
  | 4 => some .reject
  | _ => none

def sentinel : Fragment Nat :=
  ⟨driver_chars% "Runtime_Base + 2 + Names.Operation_Kind'Pos (Names.Operation_Kind'Last)",
    runtime.run + 2 + opPosition .reject⟩

theorem unknown_eq : sentinel.run = unknown := rfl

def code : Symbol → Nat
  | .caller .main => 0
  | .caller (.routine i) => i
  | .root => root.run
  | .fn i => functions.run + i
  | .proc i => procedures.run + i
  | .runtime op => runtime.run + 1 + opPosition op

def decode (n : Nat) : Option Symbol :=
  if n = 0 then some (.caller .main)
  else if n < root.run then some (.caller (.routine n))
  else if n = root.run then some .root
  else if n ≤ procedures.run then some (.fn (n - functions.run))
  else if n ≤ runtime.run then some (.proc (n - procedures.run))
  else if n < sentinel.run then (operation (n - (runtime.run + 1))).map .runtime
  else none

theorem decode_unknown : decode unknown = none := by decide

theorem recovered {u s} (sizes : Capacities u) (active : s ∈ symbols u) :
    decode (code s) = some s ∧ code s < unknown := by
  have p := sizes.packageSize
  have f := sizes.functionSize
  have l := sizes.procedureSize
  cases s with
  | caller who =>
    cases who with
    | main => decide
    | routine i =>
      simp [symbols, packages, locals, ordinals] at active
      obtain ⟨n, bounded, rfl⟩ := active
      have below : n + 1 < root.run := by
        change n + 1 < maxRoutines + 1; omega
      simp only [code, decode, Nat.succ_ne_zero, below, ↓reduceIte, true_and]
      exact Nat.lt_trans below (show root.run < unknown by decide)
  | root => decide
  | fn i =>
    simp [symbols, locals, packages, ordinals] at active
    obtain ⟨n, bounded, rfl⟩ := active
    have pos : root.run < functions.run + (n + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos n)
    have high : functions.run + (n + 1) ≤ procedures.run :=
      Nat.add_le_add_left (show n + 1 ≤ FunctionBindings.maxFunctions by omega) _
    have nz : functions.run + (n + 1) ≠ 0 := by omega
    simp only [code, decode, nz, Nat.not_lt_of_ge (Nat.le_of_lt pos), Nat.ne_of_gt pos, high, ↓reduceIte,
      Nat.add_sub_cancel_left, true_and]
    exact Nat.lt_of_le_of_lt high (show procedures.run < unknown by decide)
  | proc i =>
    simp [symbols, locals, packages, ordinals] at active
    obtain ⟨n, bounded, rfl⟩ := active
    have pos : procedures.run < procedures.run + (n + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos n)
    have gt := Nat.lt_trans (show root.run < procedures.run by decide) pos
    have high : procedures.run + (n + 1) ≤ runtime.run :=
      Nat.add_le_add_left (show n + 1 ≤ ProcedureBindings.maxProcedures by omega) _
    have nz : procedures.run + (n + 1) ≠ 0 := by omega
    simp only [code, decode, nz, Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.ne_of_gt gt, Nat.not_le_of_gt pos, high,
      ↓reduceIte, Nat.add_sub_cancel_left, true_and]
    exact Nat.lt_of_le_of_lt high (show runtime.run < unknown by decide)
  | runtime op => cases op <;> decide

theorem injective {u s t} (sizes : Capacities u) (a : s ∈ symbols u) (b : t ∈ symbols u)
    (same : code s = code t) : s = t := by
  have h := (recovered sizes a).1
  rw [same, (recovered sizes b).1, Option.some.injEq] at h
  exact h.symm

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
