module

public import Silver.ProtectedAliNativeResolve

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open PackageBindings

/-! Disjoint ranges are interpreted by their active ordinal lists.
Source_Edge uses the original source table and Local_Edge uses physical
positions. They do not inspect the exported graph or the producer's
classification of a site. -/

def ownerTest : Fragment (Job → Bool → Nat → Bool) :=
  let fs : Fragment (Job → Nat → Bool) :=
    ⟨driver_chars% "Name in Function_Base + 1 .. Function_Base + Main_Functions.Count",
     fun u n => decide (functions.run < n ∧ n ≤ functions.run + u.analysis.mainFunctions.items.length)⟩
  let ps : Fragment (Job → Nat → Bool) :=
    ⟨driver_chars% "Name in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count",
     fun u n => decide (procedures.run < n ∧ n ≤ procedures.run + u.analysis.mainProcedures.items.length)⟩
  let rs : Fragment (Job → Nat → Bool) :=
    ⟨driver_chars% "Name in 1 .. Info.Routine_Count",
     fun u n => decide (0 < n ∧ n ≤ u.analysis.packageInfo.routines.length)⟩
  ⟨driver_chars% "(if Main then Name = 0 or else " +++ fs.source +++ driver_chars% "\n       or else " +++
    ps.source +++ driver_chars% "\n      else Name = Package_Root or else " +++ rs.source +++ [')'],
    fun u main n => if main then decide (n = 0) || fs.run u n || ps.run u n
      else decide (n = root.run) || rs.run u n⟩

private theorem ordinal_range (n size base : Nat) (make : Nat → Symbol)
    (encoding : ∀ i, code (make i) = base + i) :
    n ∈ (ordinals size make).map code ↔ base < n ∧ n ≤ base + size := by
  simp only [ordinals, List.map_map, List.mem_map, Function.comp_def, encoding, List.mem_range]
  constructor
  · rintro ⟨i, before, rfl⟩
    omega
  · rintro ⟨pos, bound⟩
    exact ⟨n - base - 1, by omega, by omega⟩

theorem owner_iff (u m n) : ownerTest.run u m n = true ↔ n ∈ (owners u m).map code := by
  simp only [ownerTest]
  cases m with
  | false =>
    simp only [owners, Bool.false_eq_true, ↓reduceIte, packages, List.map_cons, List.mem_cons,
      Bool.or_eq_true, decide_eq_true_eq, code]
    rw [ordinal_range _ _ 0 (fun i => .caller (.routine i)) (by intro i; simp [code]), Nat.zero_add]
  | true =>
    simp only [owners, ↓reduceIte, locals, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append, Bool.or_eq_true, decide_eq_true_eq, code, or_assoc]
    rw [ordinal_range _ _ functions.run Symbol.fn (fun _ => rfl),
      ordinal_range _ _ procedures.run Symbol.proc (fun _ => rfl)]

theorem owner_pass {u m s} (owner : s ∈ owners u m) : ownerTest.run u m (code s) = true :=
  (owner_iff _ _ _).mpr (List.mem_map.mpr ⟨s, owner, rfl⟩)

def sourceTest : Fragment (Job → Caller → Nat → Bool) :=
  let inRange : Fragment (Job → Nat → Bool) :=
    ⟨driver_chars% "Target not in 1 .. Info.Routine_Count",
     fun u i => decide (¬(0 < i ∧ i ≤ u.analysis.packageInfo.routines.length))⟩
  let mainRead : Fragment (Job → Nat → Bool) :=
    ⟨driver_chars% "Info.Main_Direct_Callees (Target)",
     fun u i => RoutineSet.get u.analysis.packageInfo.mainDirectCallees i⟩
  let ordinary : Fragment (Job → Nat → Bool) :=
    ⟨driver_chars% "Owner in Info.Protected_Routine_Count + 1 .. Info.Routine_Count",
     fun u owner => decide (u.analysis.packageInfo.protectedRoutineCount < owner ∧
       owner ≤ u.analysis.packageInfo.routines.length)⟩
  let earlier : Fragment (Nat → Nat → Bool) :=
    ⟨driver_chars% "Target < Owner", fun owner i => decide (i < owner)⟩
  let packageRead : Fragment (Job → Nat → Nat → Bool) :=
    ⟨driver_chars% "Info.Routines (Owner).Direct_Callees (Target)",
     fun u owner i => RoutineSet.get (u.analysis.packageInfo.routineAt owner).directCallees i⟩
  ⟨driver_chars% "(if " +++ inRange.source +++ driver_chars% " then False\n      elsif Owner = 0 then " +++
    mainRead.source +++ driver_chars% "\n      elsif " +++ ordinary.source +++ driver_chars% " then\n        " +++
    earlier.source +++ driver_chars% " and then " +++ packageRead.source +++ driver_chars% "\n      else False)",
    fun u owner i => if inRange.run u i then false else match owner with
      | .main => mainRead.run u i
      | .routine j => if ordinary.run u j then earlier.run j i && packageRead.run u j i else false⟩

theorem source_pass {unit who id} (edge : sourceEdge unit who id) :
    sourceTest.run unit who id = true := by
  obtain ⟨bounded, direct, order⟩ := edge
  cases who with
  | main =>
    obtain ⟨positive, _, bit⟩ := direct
    simp only [sourceTest]
    simp [positive, bounded, bit]
  | routine owner =>
    obtain ⟨_, within, positive, _, bit⟩ := direct
    obtain ⟨ordinary, earlier⟩ := order owner rfl
    simp only [sourceTest]
    simp [positive, bounded, within, ordinary, earlier, bit]

/-- A local owner or target only arises from a successful search of its
active table. The two ordinal spaces stay disjoint even at equal indices. -/
def localTest : Fragment (Job → Symbol → Symbol → Bool) :=
  let ff : Fragment (Job → Nat → Nat → Bool) :=
    ⟨driver_chars% "Main_Functions.Items (Target - Function_Base).First <\n                   Main_Functions.Items (Owner - Function_Base).First",
     fun u i j => decide (fnStart u i < fnStart u j)⟩
  let fp : Fragment (Job → Nat → Nat → Bool) :=
    ⟨driver_chars% "Main_Functions.Items (Target - Function_Base).First <\n                   Main_Procedures.Items (Owner - Procedure_Base).First",
     fun u i j => decide (fnStart u i < procStart u j)⟩
  let pp : Fragment (Job → Nat → Nat → Bool) :=
    ⟨driver_chars% "Main_Procedures.Items (Target - Procedure_Base).First <\n                   Main_Procedures.Items (Owner - Procedure_Base).First",
     fun u i j => decide (procStart u i < procStart u j)⟩
  ⟨driver_chars% r###"(if Target in Function_Base + 1 .. Function_Base + Main_Functions.Count then
        Owner = 0
        or else (Owner in Function_Base + 1 .. Function_Base + Main_Functions.Count
                 and then "### +++ ff.source +++ driver_chars% r###")
        or else (Owner in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count
                 and then "### +++ fp.source +++ driver_chars% r###")
      elsif Target in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count then
        Owner = 0
        or else (Owner in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count
                 and then "### +++ pp.source +++ driver_chars% ")\n      else False)",
   fun u owner target => match target, owner with
     | .fn _, .caller .main | .proc _, .caller .main => true
     | .fn i, .fn j => ff.run u i j
     | .fn i, .proc j => fp.run u i j
     | .proc i, .proc j => pp.run u i j
     | _, _ => false⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
