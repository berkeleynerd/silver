module

public import Silver.ScalarCallPackageBody

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.PackageBody
open Packages

/-- Install the ordinary body at its completion-order identity. Other entries
are unchanged, including their raw-domain behavior. -/
def Body.extend (body : Body) (schema : StateSchema) (library : RoutineLibrary) : RoutineLibrary :=
  let previous := library.environment
  let identity := previous.signatures.length + 1
  let environment : SharedEnvironment := {
    signatures := previous.signatures ++ [body.signature]
    functions := fun called globals inputs =>
      if called = identity then
        match body.signature with
        | .function _ => (body.total schema globals inputs).2.headD (.integer 0)
        | .procedure _ => .integer 0
      else previous.functions called globals inputs
    procedures := fun called globals inputs =>
      if called = identity then
        match body.signature with
        | .function _ => (globals, [])
        | .procedure _ => body.total schema globals inputs
      else previous.procedures called globals inputs }
  ⟨environment, library.effects ++ [⟨body.signature, body.effects⟩]⟩

theorem Body.extend_previous (body : Body) (schema : StateSchema) (library : RoutineLibrary)
    {identity} (earlier : identity ≤ library.environment.signatures.length) :
    (body.extend schema library).environment.functions identity = library.environment.functions identity ∧
      (body.extend schema library).environment.procedures identity = library.environment.procedures identity := by
  have apart : identity ≠ library.environment.signatures.length + 1 := by omega
  exact ⟨by funext globals inputs; simp only [extend, apart, ↓reduceIte],
    by funext globals inputs; simp only [extend, apart, ↓reduceIte]⟩

theorem Body.extend_typed {body : Body} {schema : StateSchema} {library : RoutineLibrary}
    (previous : library.environment.Typed schema) (valid : schema.Valid)
    (covered : body.effects.CoveredBy schema) (sound : body.Sound schema)
    (writes : body.WriteFrame) (locality : body.LocalOn schema) :
    (body.extend schema library).environment.Typed schema := by
  constructor
  · intro identity signature found globals fit inputs args
    rcases lookupRoutine_append (earlier := library.environment.signatures) (item := body.signature) found with
      ⟨old, known⟩ | ⟨current, equal⟩
    · have apart : identity ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, apart, ↓reduceIte] using previous.functions identity signature known globals fit inputs args
    · have permitted : ArgumentsFit body.signature.inputTypes inputs := by
        simpa only [← equal, RoutineSignature.inputTypes] using args
      have returned := (body.total_reached valid covered sound writes locality fit permitted).2.2
      rw [← equal] at returned
      change signature.result.Contains (if identity = _ then _ else _)
      simp only [current, ↓reduceIte, ← equal]
      exact singleton_result_contains returned
  · intro identity signature found globals fit inputs args
    rcases lookupRoutine_append (earlier := library.environment.signatures) (item := body.signature) found with
      ⟨old, known⟩ | ⟨current, equal⟩
    · have apart : identity ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, apart, ↓reduceIte] using previous.procedures identity signature known globals fit inputs args
    · have permitted : ArgumentsFit body.signature.inputTypes inputs := by
        simpa only [← equal, RoutineSignature.inputTypes] using args
      have returned := (body.total_reached valid covered sound writes locality fit permitted).2
      simpa only [extend, current, ↓reduceIte, ← equal, RoutineSignature.outputTypes] using returned

theorem Body.extend_localOn (body : Body) {schema : StateSchema} {library : RoutineLibrary}
    (previous : library.environment.LocalOn library.effects) (valid : schema.Valid)
    (covered : body.effects.CoveredBy schema) :
    (body.extend schema library).environment.LocalOn (body.extend schema library).effects := by
  have length : library.environment.signatures.length = library.effects.length := by simp [previous.footprints.1]
  let summary : RoutineEffects := ⟨body.signature, body.effects⟩
  constructor
  · constructor
    · simp [extend, previous.footprints.1]
    · intro identity routine found globals inputs
      rcases lookupRoutine_append (earlier := library.effects) (item := summary) found with
        ⟨old, known⟩ | ⟨current, rfl⟩
      · have apart : identity ≠ library.environment.signatures.length + 1 := by omega
        simpa only [extend, apart, ↓reduceIte] using previous.footprints.2 identity routine known globals inputs
      · have current : identity = library.environment.signatures.length + 1 := by omega
        cases kind : body.signature with
        | function => simpa only [extend, current, ↓reduceIte, kind] using changesOnly_refl body.effects.writes globals
        | procedure => simpa only [extend, current, ↓reduceIte, kind] using body.total_changes schema globals inputs
  · intro identity routine found left right inputs same
    rcases lookupRoutine_append (earlier := library.effects) (item := summary) found with
      ⟨old, known⟩ | ⟨current, rfl⟩
    · have apart : identity ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, apart, ↓reduceIte] using previous.functions identity routine known left right inputs same
    · have current : identity = library.environment.signatures.length + 1 := by omega
      cases kind : body.signature with
      | function =>
        simpa only [extend, current, ↓reduceIte, kind] using
          congrArg (fun values => values.headD (.integer 0)) (body.total_local valid covered inputs same).1
      | procedure => simp only [extend, current, ↓reduceIte, kind]
  · intro identity routine found left right inputs same
    rcases lookupRoutine_append (earlier := library.effects) (item := summary) found with
      ⟨old, known⟩ | ⟨current, rfl⟩
    · have apart : identity ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, apart, ↓reduceIte] using previous.procedures identity routine known left right inputs same
    · have current : identity = library.environment.signatures.length + 1 := by omega
      cases kind : body.signature with
      | function => simpa only [extend, current, ↓reduceIte, kind] using And.intro (rfl : ([] : List ScalarFunctions.Value) = []) same
      | procedure => simpa only [extend, current, ↓reduceIte, kind] using body.total_local valid covered inputs same

end Silver.ScalarFunctions.Occurrence.Mixed.PackageBody
