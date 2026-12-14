module

public import Silver.ProtectedEnvironmentExecution
public import Silver.ProtectedEdgeAcquisition

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Packages ProtectedObjects EnvironmentTrace

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

/-- The table belongs to this source reading. Its ordered execution is
obtained for each process input, including failed argument validation.
Each acquisition belongs to a run of that table and has a corresponding visit. -/
structure Reading.EnvironmentSafety (reading : Reading ctx sources) extends Reading.Safety reading where
  ordered : ∀ raw, ∃ actions, table.EnvironmentRun raw actions ∧
    ∀ a ∈ actions, ∃ visit, table.Acquired a.caller visit a ∧
      Locking.ActivePriority 48 97 reading.metadata a.caller 48 ∧
      Locking.ActivePriority 48 97 reading.metadata (.routine a.request.identity) 97 ∧
      ∀ next, ¬Locking.Direct reading.metadata (.routine a.request.identity) next

theorem Reading.environment_safety (reading : Reading ctx sources) : Nonempty reading.EnvironmentSafety := by
  obtain ⟨safe⟩ := reading.protected_safety
  have edges : reading.WrapperEdges := by
    intro row member i env source
    exact reading.ordinary_edges member source
  exact ⟨⟨safe, safe.table.environment_run edges reading.main_edges⟩⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
