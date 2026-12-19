module

public import Silver.ProtectedToolRoute

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

def packageReportPath (unit : Job) : String :=
  "obj/gnatprove/" ++ stem (packageName unit.sources unit.analysis.packageInfo) ++ "~1.spark"

def mainReportPath := Gate.mainFile

private theorem publish_last (ok : Request → Bool) (prior : List Request) (fresh : .publish ∉ prior) :
    .publish ∈ run ok (prior ++ [.publish]) ↔ run ok (prior ++ [.publish]) = prior ++ [.publish] := by
  induction prior with
  | nil => cases passed : ok .publish <;> simp [run, passed]
  | cons next rest ih =>
    obtain ⟨distinct, fresh⟩ := List.ne_and_not_mem_of_not_mem_cons fresh
    cases passed : ok next <;> simp [run, passed, distinct, ih fresh]

/-- The guarded trace reaches Publish exactly when every request succeeds,
including each comparison after the two tool invocations. This statement
also covers every possible failed response, independently of tool fidelity. -/
theorem publish_iff (ok : Request → Bool) (unit : Job) :
    .publish ∈ run ok (route unit) ↔ ∀ request ∈ route unit, ok request = true := by
  let prior := writes unit ++ [.prove unit] ++ reports unit ++ [.libraries (.same .afterProof) unit.libraries] ++
    compared unit .afterProof ++ [.build unit] ++ compared unit .afterBuild ++
    [.libraries (.same .afterBuild) unit.libraries]
  have fresh : Request.publish ∉ prior := by
    cases selected : mode unit.analysis <;> cases configured : unit.configuration <;>
      simp [prior, writes, reports, compared, packageFiles, selected, configured]
  have same : route unit = prior ++ [.publish] := by
    simp only [prior, route_exact, List.append_assoc, List.cons_append, List.nil_append]
  rw [← run_iff, same]
  exact publish_last ok prior fresh

/-- The environment supplies successful I/O with the exact requested bytes
in the private workspace. Project text is written once. Its stability
between commands is a distinct environmental fact. -/
structure Workspace where
  author : Access → String → Option Source
  configuration : Access → String → Option String
  libraries : Access → List (String × String)
  project : Phase → String → Option String

structure Stable (unit : Job) (workspace : Workspace) : Prop where
  author : ∀ op file, file ∈ [unit.specification, unit.body, unit.main] →
    workspace.author op file.1 = some file.2
  configuration : ∀ op file, unit.configuration = some file →
    workspace.configuration op file.1 = some file.2
  libraries : ∀ op, workspace.libraries op = unit.libraries
  project : ∀ phase, workspace.project phase unit.project.1 = some unit.project.2

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
