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

def ownerTest : Fragment (Job → Bool → Symbol → Bool) :=
  let fs : Fragment (Job → List Symbol) :=
    ⟨driver_chars% "Name in Function_Base + 1 .. Function_Base + Main_Functions.Count",
     fun u => ordinals u.analysis.mainFunctions.items.length .fn⟩
  let ps : Fragment (Job → List Symbol) :=
    ⟨driver_chars% "Name in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count",
     fun u => ordinals u.analysis.mainProcedures.items.length .proc⟩
  let rs : Fragment (Job → List Symbol) :=
    ⟨driver_chars% "Name in 1 .. Info.Routine_Count", packages⟩
  ⟨driver_chars% "(if Main then Name = 0 or else " +++ fs.source +++ driver_chars% "\n       or else " +++
    ps.source +++ driver_chars% "\n      else Name = Package_Root or else " +++ rs.source +++ [')'],
    fun u main s => if main then decide (s = .caller .main ∨ s ∈ fs.run u ∨ s ∈ ps.run u)
      else decide (s = .root ∨ s ∈ rs.run u)⟩

theorem owner_iff (u main s) : ownerTest.run u main s = true ↔ s ∈ owners u main := by
  simp only [ownerTest]
  cases main <;> simp [owners, locals]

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
