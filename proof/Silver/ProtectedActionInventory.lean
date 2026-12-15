module

public import Silver.ProtectedRoutineChecks
public import Silver.ProtectedActionLibraryHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionRuntime
open Compose Predicate ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageInitializers
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers

/-- The complete protected operation inventory uses the same installations
and successive callable environments as the actual source history. -/
inductive Inventory (file : OriginalFile) (calls : Completion.Calls) (declarationCalls : OrdinaryCalls)
    (specText : Silver.Source) (specResult : ApplicationAdmission.SpecificationResult) (seeds : List ConstantSeed) :
    Prefix → RoutineLibrary → List BodyFrame.OperationRow → Prefix → RoutineLibrary → List Predicate.Check → Prop
  | nil (p library) : Inventory file calls declarationCalls specText specResult seeds p library [] p library []
  | cons {p library row rows finalP finalLibrary checks rest} (i : Installation)
      (source : i.Original file calls declarationCalls row specText specResult seeds
        ⟨p, ScalarProcedures.LocalTable.empty, library⟩)
      (checked : CheckedAction row.info.stateSchema
        (i.body file calls (packageHeader file.prefixBytes row.before row.info) seeds
          ⟨p, ScalarProcedures.LocalTable.empty, library⟩ row.result))
      (inventory : i.checks file calls row specText specResult seeds
        ⟨p, ScalarProcedures.LocalTable.empty, library⟩ = some checks)
      (later : Inventory file calls declarationCalls specText specResult seeds
        (i.nextPrefix file calls row seeds p library) (i.nextLibrary file calls row seeds p library)
        rows finalP finalLibrary rest) :
      Inventory file calls declarationCalls specText specResult seeds p library (row :: rows)
        finalP finalLibrary (checks ++ rest)

theorem Inventory.history {file calls declarations specText specResult seeds p library rows finalP finalLibrary checks}
    (inventory : Inventory file calls declarations specText specResult seeds p library rows finalP finalLibrary checks) :
    LibraryHistory file calls declarations specText specResult seeds p library rows finalP finalLibrary := by
  induction inventory with
  | nil => exact .nil _ _
  | cons i source checked _ _ tail => exact .cons i source checked tail

theorem Inventory.fragment {file calls declarations specText specResult seeds p library rows finalP finalLibrary checks}
    (inventory : Inventory file calls declarations specText specResult seeds p library rows finalP finalLibrary checks) :
    ∀ check ∈ checks, check.InFragment := by
  induction inventory with
  | nil => simp
  | cons i source _ recorded _ tail =>
    obtain ⟨head, actual, bounded⟩ := source.checks_complete
    cases Option.some.inj (actual.symm.trans recorded)
    intro check member
    exact (List.mem_append.mp member).elim (bounded check) (tail check)

/-- No operation is dropped when collecting obligations. In particular,
unused actions retain their declaration, output, body and result checks. -/
theorem LibraryHistory.inventory {file calls declarations specText specResult seeds p library rows finalP finalLibrary}
    (history : LibraryHistory file calls declarations specText specResult seeds p library rows finalP finalLibrary) :
    ∃ checks, Inventory file calls declarations specText specResult seeds p library rows finalP finalLibrary checks := by
  induction history with
  | nil => exact ⟨[], .nil _ _⟩
  | cons i source checked _ ih =>
    obtain ⟨head, recorded, _⟩ := source.checks_complete
    obtain ⟨tail, later⟩ := ih
    exact ⟨head ++ tail, .cons i source checked recorded later⟩

end Silver.Packages.ProtectedObjects.ActionRuntime
