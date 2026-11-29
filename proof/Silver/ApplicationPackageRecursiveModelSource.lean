module

public import Silver.ApplicationPackageRecursiveModel
public import Silver.ApplicationPackageReaderEffectsImports

@[expose] public section

namespace Silver.ApplicationPackageBodies.RecursiveModel
open ApplicationPackages Compose Predicate Recursive
open ApplicationPackageSourceEffects

set_option backward.dsimp.instances true

/-- Primitive and effect fields which the three recursive calls will share. -/
noncomputable def baseReaders (library : RecursiveSource.Libraries) (effects : ApplicationPackageEffects.Imports)
    (seed : Readers) : Readers :=
  SourceSyntax.sourceReaders (library.readers (ReaderEffectsImports.boundReaders effects seed))

/-- Install this one solution under the original call symbols, before primitive
and effect composition, together with the executable Valid_Body guard. -/
noncomputable def install (base seed : Readers) : Readers :=
  {seed with
    statement := {useTail seed.statement (fun s stop required => solve base ⟨.tail stop required, s⟩) with
      validBody := ApplicationPackageCalls.bodyValidCheck
      applicationBasic := applicationBasic (nativeBasicReaders base.basic)}
    tail := useStatement seed.tail (fun s => solve base ⟨.statement, s⟩)}

noncomputable def packageOther (library : RecursiveSource.Libraries) (effects : ApplicationPackageEffects.Imports)
    (seed : Readers) : Readers := install (baseReaders library effects seed) seed

noncomputable def raw (library : RecursiveSource.Libraries) (effects : ApplicationPackageEffects.Imports)
    (seed : Readers) : Readers :=
  ReaderEffectsImports.boundReaders effects (packageOther library effects seed)

/-- Normalization preserves all installed recursive calls and reproduces the
same primitive fields used during the well-founded construction. -/
theorem normalized (library : RecursiveSource.Libraries) (effects : ApplicationPackageEffects.Imports) (seed : Readers) :
    SourceSyntax.sourceReaders (library.readers (raw library effects seed)) = readers (baseReaders library effects seed) :=
  rfl

/-- Recover the actual, unnormalized source-body equations, including the
original imported Basic calls throughout their native domains. -/
theorem definitions (library : RecursiveSource.Libraries) (effects : ApplicationPackageEffects.Imports) (seed : Readers) :
    RecursiveSource.Definitions library (raw library effects seed) := by
  let other := raw library effects seed
  have model : Equations (SourceSyntax.sourceReaders (library.readers other)) NativeDomain := by
    rw [show SourceSyntax.sourceReaders (library.readers other) = readers (baseReaders library effects seed) from
      normalized library effects seed]
    exact equations _
  refine ⟨?_, ?_, ?_⟩
  · intro s legal
    exact (library.basic_imports other s legal).trans (model.basic s legal)
  · intro s legal
    obtain ⟨fuel, result⟩ := model.statement s legal
    refine ⟨fuel, ?_⟩
    rw [library.statement_imports other]
    exact result
  · intro s legal stop required
    obtain ⟨fuel, result⟩ := model.tail s legal stop required
    refine ⟨fuel, ?_⟩
    rw [library.statement_imports other]
    exact result

theorem native_equations (library : RecursiveSource.Libraries) (effects : ApplicationPackageEffects.Imports)
    (seed : Readers) :
    Equations (nativeReaders (SourceSyntax.sourceReaders (library.readers (raw library effects seed)))) NativeDomain := by
  rw [SourceSyntax.sourceReaders_native]
  exact RecursiveSource.equations library _ (definitions library effects seed)

end Silver.ApplicationPackageBodies.RecursiveModel
