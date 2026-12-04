module

public import Silver.ApplicationUnits
public import Silver.PredicateChecks
public import Silver.SequenceEffects

@[expose] public section

/-! Shared external-tool interfaces for original-source applications. These
interfaces specify the original Bundle, typed generated checks and process
result without importing an application reader or choosing a source meaning.
Their existing names and statements are retained for conditional legacy proofs. -/
namespace Silver.ApplicationPackageOriginal.OriginalTools

def BoundedFragment (checks : List Predicate.Check) : Prop :=
  ∀ check ∈ checks, check.InFragment

structure Tools (Artifact : Type) where
  parse : ApplicationUnits.Bundle → Nat → Prop
  generate : ApplicationUnits.Bundle → List Predicate.Check → Nat → Prop
  prove : List Predicate.Check → Nat → Prop
  verifyFixedLibrary : Nat → Prop
  build : ApplicationUnits.Bundle → Artifact → Nat → Prop
  execute : Artifact → Sequence.Environment → Output.Runtime.ProcessResult → Prop

inductive Pipeline {Artifact : Type} (tools : Tools Artifact)
    (sources : ApplicationUnits.Bundle) : Artifact → Nat → Prop
  | complete {checks : List Predicate.Check} {artifact : Artifact}
      {parseSteps generateSteps proofSteps librarySteps buildSteps : Nat} :
      tools.parse sources parseSteps → tools.generate sources checks generateSteps →
      tools.prove checks proofSteps → tools.verifyFixedLibrary librarySteps →
      tools.build sources artifact buildSteps →
      Pipeline tools sources artifact
        (parseSteps + generateSteps + proofSteps + librarySteps + buildSteps)

end Silver.ApplicationPackageOriginal.OriginalTools
