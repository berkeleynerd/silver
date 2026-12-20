module

public import Silver.LocalInputBinding
public import Silver.LocalInputSource

@[expose] public section
noncomputable section

namespace Silver.LocalInput.Original
open ScalarFunctions.Initializers ScalarFunctions.Initializers.MainPhysical
open ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.Interactive

variable {text : Source} (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers)
variable {host : Host} {Artifact : Type} {tools : Tools.Operations Interactive.Job Artifact}

def nativeCalls (workers : PhysicalWorkers) (lexical : Scanner.Native.Library)
    (first : Nat) : Calls :=
  {calls workers with analyze := fun text => Scanner.Native.analyze lexical ⟨first, text⟩}

theorem same_calls (workers : PhysicalWorkers) (lexical : Scanner.Native.Library) (first : Nat) :
    nativeCalls workers lexical first = calls workers := by
  have same : (fun text => Scanner.Native.analyze lexical ⟨first, text⟩) = Scanner.analyze :=
    funext (fun text => Scanner.Native.analyze_eq lexical ⟨first, text⟩)
  unfold nativeCalls
  rw [same]
  rfl

include execution contracts
theorem actual_iff (lexical : Scanner.Native.Library) (first : Nat) (uses : Bool) :
    Interactive.route.eval (nativeCalls workers lexical first) text = .input uses ↔
      ∃ p, Scanner.Reading text p ∧ p.body.outputs = uses := by
  rw [same_calls]
  exact select_iff workers execution contracts uses

theorem automatic (contract : Tools.Contract (context host) tools) {uses : Bool}
    {lexical first} (chosen : Interactive.route.eval (nativeCalls workers lexical first) text = .input uses) :
    Scanner.Native.Checked ∧ Nonempty Scanner.Native.Library ∧
    ∃ reading : Tools.Reading (context host) text, ∃ artifact steps,
      Bound workers host text reading.program reading.job ∧ reading.job.replies = uses ∧
      Tools.Execution tools reading artifact steps := by
  obtain ⟨p, source, rfl⟩ := (actual_iff workers execution contracts _ _ _).mp chosen
  let reading : Tools.Reading (context host) text := ⟨p, Scanner.reading_iff.mp source⟩
  obtain ⟨artifact, steps, executionProof⟩ := Tools.automatic_pipeline contract reading
  have binding := bound workers execution contracts reading
  exact ⟨Scanner.Native.checked, ⟨Scanner.Native.concrete⟩, reading, artifact, steps, binding,
    congrArg Interactive.Job.replies binding.snapshots, executionProof⟩

end Silver.LocalInput.Original
