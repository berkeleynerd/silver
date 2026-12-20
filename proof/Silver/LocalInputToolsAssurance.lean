module

public import Silver.LocalInputRuntimeSource
public import Silver.LocalInputToolsModel

@[expose] public section

namespace Silver.LocalInput.Tools
open Output.Runtime (ProcessResult)

variable {Job Artifact : Type} {ctx : Context Job} {tools : Operations Job Artifact}
  {text : Source} {reading : Reading ctx text} {artifact : Artifact}

/-- The full five-phase run retains the concrete generated inventory and
the proof invocation that consumed it. No phase can change jobs. -/
structure Run (tools : Operations Job Artifact) (unit : Job) (output : Generated)
    (artifact : Artifact) (steps : Nat) : Prop where
  phases : ∃ p g v l b, tools.parse unit p ∧ tools.generate unit output g ∧
    tools.prove unit output v ∧ tools.verifyFixedLibrary unit l ∧ tools.build unit artifact b ∧
    steps = p + g + v + l + b

theorem checked_iff {p : Program} (valid : p.Valid) (env : Environment)
    (events : List Event) (result : ProcessResult) :
    CheckedExecution p env events result ↔ events = (p.run env).events ∧ result = p.observe env := by
  have safe := Program.assured valid env
  constructor
  · rintro ⟨s, reached, rfl, rfl⟩
    cases Option.some.inj (safe.checked.symm.trans reached)
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨p.run env, safe.checked, rfl, rfl⟩

/-- For any completed reply stream and output devices, the observations
are exactly the typed execution. Runtime calls include the actual input
setter and the accepted prefix of every output, even after an error. -/
structure Outcomes (tools : Operations Job Artifact) (artifact : Artifact)
    (p : Program) (env : Environment) : Prop where
  source : Assurance p env
  exact : ∀ events result, tools.execute artifact env events result ↔
    events = (p.run env).events ∧ result = p.observe env
  realized : tools.execute artifact env (p.run env).events (p.observe env)
  external : ∃ os, Runtime.replies os = env.input
  calls : ∀ os, Runtime.replies os = env.input → ∀ events result, tools.execute artifact env events result →
    Runtime.Returned os env.output {} events (p.run env).cursor result
  healthy : env.Healthy → tools.execute artifact env (p.run env).events
    ⟨inputFailure (p.run env).events, Sequence.intendedEffectBytes (outputs (p.run env).events)⟩

theorem outcomes (contract : Contract ctx tools) {b} (built : tools.build reading.job artifact b)
    (env : Environment) : Outcomes tools artifact reading.program env := by
  have source := Program.assured reading.valid env
  have same (events result) : tools.execute artifact env events result ↔
      events = (reading.program.run env).events ∧ result = reading.program.observe env := by
    rw [← checked_iff reading.valid env]
    exact ⟨contract.compilationPreserves reading _ _ built env events result,
      contract.compilationRealizes reading _ _ built env events result⟩
  have realizes := (same _ _).mpr ⟨rfl, rfl⟩
  refine ⟨source, same, realizes, Runtime.realizes _, ?_, ?_⟩
  · intro os replies events result ran
    obtain ⟨rfl, rfl⟩ := (same events result).mp ran
    apply Runtime.returned_iff.mpr
    rw [replies]
    exact ⟨source.trace, rfl⟩
  · intro healthy
    rw [← source.healthy healthy]
    exact realizes

structure Execution (tools : Operations Job Artifact) (reading : Reading ctx text)
    (artifact : Artifact) (steps : Nat) : Prop where
  original : ctx.original reading.job = text
  source : Discharged reading.program.checks
  generated : ∃ output, Run tools reading.job output artifact steps ∧
    Coverage tools reading.job reading.program.checks output ∧ Discharged output.checks
  allGenerated : ∀ output n, tools.generate reading.job output n →
    Coverage tools reading.job reading.program.checks output ∧ Discharged output.checks
  observations : ∀ env, Outcomes tools artifact reading.program env

/-- Any completed run on this prepared job, including an independently
chosen artifact and generated inventory, satisfies the same obligations. -/
theorem Run.execution (contract : Contract ctx tools) (reading : Reading ctx text)
    {output steps} (ran : Run tools reading.job output artifact steps) :
    Execution tools reading artifact steps := by
  obtain ⟨_, _, _, _, _, _, generated, _, _, built, _⟩ := ran.phases
  have cover := contract.generationFaithful reading _ _ generated
  have source := discharged (Program.fragment reading.valid)
  refine ⟨reading.original, source, ⟨output, ran, cover, cover.discharged reading.valid⟩,
    ?_, outcomes contract built⟩
  intro other n produced
  have otherCover := contract.generationFaithful reading other n produced
  exact ⟨otherCover, otherCover.discharged reading.valid⟩

/-- A successful job identifies the source reading from its own original
bytes. The artifact and phase count are unchanged in that reading. -/
theorem Run.from_original (contract : Contract ctx tools) {unit output steps}
    (ran : Run tools unit output artifact steps) :
    ∃ reading : Reading ctx (ctx.original unit), unit = reading.job ∧
      Execution tools reading artifact steps := by
  obtain ⟨p, _, _, _, _, parsed, _⟩ := ran.phases
  obtain ⟨reading, same⟩ := contract.parseFaithful unit p parsed
  rw [same] at ran
  exact ⟨reading, same, ran.execution contract reading⟩

/-- Source and generated discharge are obtained before invoking bounded
proof completion. Generation may eliminate a source occurrence only under
the external elimination contract. Its source schema is still proved. -/
theorem automatic_pipeline (contract : Contract ctx tools) (reading : Reading ctx text) :
    ∃ artifact steps, Execution tools reading artifact steps := by
  obtain ⟨p, parsed⟩ := contract.parseCompletes reading
  obtain ⟨output, g, generated⟩ := contract.generationCompletes _ _ parsed
  have cover := contract.generationFaithful reading _ _ generated
  have checked := cover.discharged reading.valid
  obtain ⟨v, proved⟩ := contract.boundedProofCompletes _ _ _ generated checked
  obtain ⟨l, library⟩ := contract.fixedLibraryProofCompletes _ _ parsed
  obtain ⟨artifact, b, built⟩ := contract.buildCompletes _ _ parsed
  have ran : Run tools reading.job output artifact (p + g + v + l + b) :=
    ⟨p, g, v, l, b, parsed, generated, proved, library, built, rfl⟩
  exact ⟨artifact, _, ran.execution contract reading⟩

/-- Specialize with the actual decoder and prepared job. No assumptions on
application behavior, solver input bounds, or a successful run are needed. -/
theorem validated_source (contract : Contract ctx tools) :
    Runtime.CheckedSource ∧ Contract ctx (modelTools ctx) ∧
    ∀ text p (selected : ctx.decode text = some p), ∃ artifact steps,
      Execution tools (⟨p, selected⟩ : Reading ctx text) artifact steps :=
  ⟨Runtime.checked_source, model_contract ctx, fun _ _ selected => automatic_pipeline contract ⟨_, selected⟩⟩

end Silver.LocalInput.Tools
