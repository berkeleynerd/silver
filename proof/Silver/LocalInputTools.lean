module

public import Silver.LocalInputAssurance

@[expose] public section

namespace Silver.LocalInput.Tools
open Output.Runtime (ProcessResult)

/-- The original-source endpoint supplies its decoder and job preparation.
No validity assumption is made about rejected text. Its selected program,
unchanged text and a single prepared job are shared by every phase. -/
structure Context (Job : Type) where
  decode : Source → Option Program
  valid : ∀ {text p}, decode text = some p → p.Valid
  prepare : ∀ text p, decode text = some p → Job
  original : Job → Source
  unchanged : ∀ text p selected, original (prepare text p selected) = text

structure Reading {Job : Type} (ctx : Context Job) (text : Source) where
  program : Program
  selected : ctx.decode text = some program

variable {Job Artifact : Type} {ctx : Context Job} {text : Source}

def Reading.job (reading : Reading ctx text) : Job :=
  ctx.prepare text reading.program reading.selected

theorem Reading.original (reading : Reading ctx text) : ctx.original reading.job = text :=
  ctx.unchanged _ _ _

theorem Reading.valid (reading : Reading ctx text) : reading.program.Valid :=
  ctx.valid reading.selected

theorem Reading.unique (a b : Reading ctx text) : a = b := by
  obtain ⟨p, selected⟩ := a
  obtain ⟨q, other⟩ := b
  have same := Option.some.inj (selected.symm.trans other)
  cases same
  rfl

/-- A generated check carries the position of its source schema, so equal
checks in distinct arms or on repeated read sites stay distinguishable. -/
structure Generated where
  indexed : List (Predicate.Check × Nat)

def Generated.checks (output : Generated) : Checks := output.indexed.map Prod.fst

structure Operations (Job Artifact : Type) where
  parse : Job → Nat → Prop
  generate : Job → Generated → Nat → Prop
  eliminated : Job → Nat → Predicate.Check → Prop
  prove : Job → Generated → Nat → Prop
  verifyFixedLibrary : Job → Nat → Prop
  build : Job → Artifact → Nat → Prop
  execute : Artifact → Environment → List Event → ProcessResult → Prop

variable {tools : Operations Job Artifact} {unit : Job} {output : Generated}

structure Coverage (tools : Operations Job Artifact) (unit : Job)
    (checks : Checks) (output : Generated) : Prop where
  source : ∀ check i, (check, i) ∈ output.indexed →
    ∃ schema, checks[i]? = some schema ∧ check.Refines schema
  complete : ∀ i schema, checks[i]? = some schema →
    tools.eliminated unit i schema ∨ ∃ check, (check, i) ∈ output.indexed ∧ check.Refines schema

theorem Coverage.refines {checks : Checks} (cover : Coverage tools unit checks output)
    (check) (member : check ∈ output.checks) : ∃ schema ∈ checks, check.Refines schema := by
  obtain ⟨⟨_, i⟩, found, rfl⟩ := List.mem_map.mp member
  obtain ⟨schema, selected, refined⟩ := cover.source _ i found
  exact ⟨schema, List.mem_iff_getElem?.mpr ⟨i, selected⟩, refined⟩

structure Discharged (checks : Checks) : Prop where
  bounded : Fragment checks
  safe : ∀ check ∈ checks, check.Valid
  discharged : Semantics.discharge (obligations checks) = true
  terminates : ∃ steps, steps ≤ (obligations checks).length + 1 ∧
    Semantics.DischargeSteps (obligations checks) true steps

theorem discharged {checks} (bounded : Fragment checks) : Discharged checks :=
  ⟨bounded, bounded.automatic.1, bounded.automatic.2.1, bounded.automatic.2.2⟩

theorem Coverage.discharged {p : Program} (cover : Coverage tools unit p.checks output)
    (valid : p.Valid) : Discharged output.checks :=
  Tools.discharged (Program.generated_fragment valid cover.refines)

/-- The compiler premise refers to a successful checked execution. This
relation does not assume that the interpreter succeeds, that the program
is safe, or that its events agree with the source-rendered runtimes. -/
def CheckedExecution (p : Program) (env : Environment) (events : List Event) (result : ProcessResult) : Prop :=
  ∃ s, p.checked env = some s ∧ s.events = events ∧ process events = result

/-- External premises for a job, restricted to the bounded solver fragment.
Compilation covers observations of completed calls. An external device can
block, including before an otherwise valid application would return. -/
structure Contract (ctx : Context Job) (tools : Operations Job Artifact) : Prop where
  parseCompletes : ∀ {text} (reading : Reading ctx text), ∃ n, tools.parse reading.job n
  parseFaithful : ∀ unit n, tools.parse unit n →
    ∃ reading : Reading ctx (ctx.original unit), unit = reading.job
  generationCompletes : ∀ unit n, tools.parse unit n → ∃ output k, tools.generate unit output k
  generationFaithful : ∀ {text} (reading : Reading ctx text) output k,
    tools.generate reading.job output k → Coverage tools reading.job reading.program.checks output
  boundedProofCompletes : ∀ unit output k, tools.generate unit output k → Discharged output.checks →
    ∃ n, tools.prove unit output n
  fixedLibraryProofCompletes : ∀ unit n, tools.parse unit n → ∃ k, tools.verifyFixedLibrary unit k
  buildCompletes : ∀ unit n, tools.parse unit n → ∃ artifact k, tools.build unit artifact k
  compilationPreserves : ∀ {text} (reading : Reading ctx text) artifact k,
    tools.build reading.job artifact k → ∀ env events result, tools.execute artifact env events result →
      CheckedExecution reading.program env events result
  compilationRealizes : ∀ {text} (reading : Reading ctx text) artifact k,
    tools.build reading.job artifact k → ∀ env events result, CheckedExecution reading.program env events result →
      tools.execute artifact env events result

end Silver.LocalInput.Tools
