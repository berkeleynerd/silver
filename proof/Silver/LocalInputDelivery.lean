module

public import Silver.LocalInputOriginal
public import Silver.LocalInputPublication

@[expose] public section
noncomputable section

namespace Silver.LocalInput.Original
open ScalarFunctions.Initializers ScalarFunctions.Initializers.MainPhysical
open ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

variable {text : Source} (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers)
    {host : Host} {Artifact : Type} {tools : Tools.Operations Interactive.Job Artifact}
    {issued : Interactive.Issuance} {w : Workspace}

/-- One concrete generated inventory, its proof invocation, the artifact
and the response trace are shared. Observations include calls on every
returning environment, including errors and previously latched streams. -/
structure Delivery (tools : Tools.Operations Interactive.Job Artifact) (issued : Interactive.Issuance)
    (w : Workspace) (reading : Tools.Reading (context host) text) (artifact : Artifact) (steps : Nat) : Prop where
  source : Bound workers host text reading.program reading.job
  pipeline : Tools.Execution tools reading artifact steps
  invocation : ∃ output, Tools.Run tools reading.job output artifact steps ∧
    Tools.Coverage tools reading.job reading.program.checks output ∧ Tools.Discharged output.checks ∧
    Interactive.Publication tools issued w reading.job output artifact steps

include execution contracts

/-- For any selected original input job, not only the example or a chosen
model producer, stable files and faithful issuance let the verified
driver reach publication. A device can still block when the artifact runs. -/
theorem delivered (contract : Tools.Contract (context host) tools)
    {lexical first uses}
    (chosen : Interactive.route.eval (nativeCalls workers lexical first) text = .input uses)
    (stable : Interactive.Stable (Interactive.prepare host text uses) w)
    (producer : Interactive.Producer tools issued) :
    Scanner.Native.Checked ∧ Nonempty Scanner.Native.Library ∧
    CurrentSource.Correspondence (CurrentSource.readers workers execution contracts).physical ∧
    ApplicationPackageImport.SourceChecks.CheckedSource ∧
    ∃ reading : Tools.Reading (context host) text, ∃ artifact steps,
      reading.job.replies = uses ∧ Delivery workers tools issued w reading artifact steps := by
  obtain ⟨checked, lexicalModel, reading, artifact, steps, binding, replies, pipeline⟩ :=
    automatic workers execution contracts contract chosen
  have same : reading.job = Interactive.prepare host text uses := by
    rw [← replies]
    exact binding.snapshots.trans (congrArg (Interactive.prepare host text)
      (congrArg Interactive.Job.replies binding.snapshots).symm)
  obtain ⟨output, ran, cover, proved⟩ := pipeline.generated
  have publication := Interactive.published ran (same.symm ▸ stable) producer
  exact ⟨checked, lexicalModel, CurrentSource.actual_correspondence _,
    ApplicationPackageImport.SourceChecks.checked_source, reading, artifact, steps, replies,
    binding, pipeline, output, ran, cover, proved, publication⟩

/-- Every other observed completion is checked against that job's
original bytes, including its actual generated inventory. -/
theorem delivered_run (contract : Tools.Contract (context host) tools)
    {unit output artifact steps} (ran : Tools.Run tools unit output artifact steps)
    (stable : Interactive.Stable unit w) (producer : Interactive.Producer tools issued) :
    ∃ reading : Tools.Reading (context host) unit.main.2,
      unit = reading.job ∧ Bound workers host unit.main.2 reading.program unit ∧
      Tools.Execution tools reading artifact steps ∧
      Tools.Coverage tools unit reading.program.checks output ∧ Tools.Discharged output.checks ∧
      Interactive.Publication tools issued w unit output artifact steps := by
  obtain ⟨reading, binding, same, pipeline⟩ := completed workers execution contracts contract ran
  obtain ⟨_, g, _, _, _, _, generated, _⟩ := ran.phases
  have credit := pipeline.allGenerated output g (same ▸ generated)
  have coverage := Eq.mp (congrArg (fun job => Tools.Coverage tools job reading.program.checks output)
    same.symm) credit.1
  exact ⟨reading, same, binding, pipeline, coverage, credit.2,
    Interactive.published ran stable producer⟩

end Silver.LocalInput.Original
