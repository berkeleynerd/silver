module

public import Silver.PredicateChecks
public import Silver.SequenceEffects

@[expose] public section

namespace Silver.OriginalSourceTools

/-- External observations on one unchanged input. The reader determines
whether this input uses the verified fixed library. -/
structure Operations (Input Artifact : Type) where
  parse : Input → Nat → Prop
  generate : Input → List Predicate.Check → Nat → Prop
  prove : List Predicate.Check → Nat → Prop
  verifyFixedLibrary : Nat → Prop
  build : Input → Artifact → Nat → Prop
  execute : Artifact → Sequence.Environment → Output.Runtime.ProcessResult → Prop

def Operations.libraryEvidence {Input Artifact} (tools : Operations Input Artifact) (required : Bool) (steps : Nat) : Prop :=
  if required then tools.verifyFixedLibrary steps else steps = 0

inductive Pipeline {Input Artifact} (tools : Operations Input Artifact) (source : Input) (library : Bool) :
    Artifact → Nat → Prop
  | complete {artifact checks parseSteps generateSteps proofSteps librarySteps buildSteps} :
      tools.parse source parseSteps → tools.generate source checks generateSteps → tools.prove checks proofSteps →
      tools.libraryEvidence library librarySteps → tools.build source artifact buildSteps →
      Pipeline tools source library artifact (parseSteps + generateSteps + proofSteps + librarySteps + buildSteps)

end Silver.OriginalSourceTools
