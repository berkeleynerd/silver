module

public import Silver.ScalarCallPackageBody
public import Silver.PackageLibrarySafety

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.PackageBody
open Packages
open ScalarProcedures (World Return)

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
        | .function _ => (body.total schema .static globals inputs).2.outputs.headD (.integer 0)
        | .procedure _ => .integer 0
      else previous.functions called globals inputs
    procedures := fun called world globals inputs =>
      if called = identity then
        match body.signature with
        | .function _ => (globals, [])
        | .procedure _ =>
          let result := body.total schema world globals inputs
          (result.1, result.2.outputs)
      else previous.procedures called world globals inputs }
  ⟨environment, library.effects ++ [⟨body.signature, body.effects⟩], library.nextProcedure (body.procedureEntry schema)⟩

theorem Body.extend_previous (body : Body) (schema : StateSchema) (library : RoutineLibrary)
    {identity} (earlier : identity ≤ library.environment.signatures.length) :
    (body.extend schema library).environment.functions identity = library.environment.functions identity ∧
      (body.extend schema library).environment.procedures identity = library.environment.procedures identity := by
  have apart : identity ≠ library.environment.signatures.length + 1 := by omega
  exact ⟨by funext globals inputs; simp only [extend, apart, ↓reduceIte],
    by funext world globals inputs; simp only [extend, apart, ↓reduceIte]⟩

theorem Body.extend_procedures {body : Body} {schema : StateSchema} {library : RoutineLibrary}
    (previous : library.ValidProcedures schema) (valid : schema.Valid)
    (covered : body.effects.CoveredBy schema) (sound : body.Sound schema)
    (writes : body.WriteFrame) (locality : body.LocalOn schema) :
    (body.extend schema library).ValidProcedures schema := by
  intro id entry found
  exact RoutineLibrary.nextProcedure_valid previous
    (fun _ known => body.procedureEntry_valid valid covered sound writes locality known) found

theorem Body.extend_entry (body : Body) (schema : StateSchema) (library : RoutineLibrary) :
    (body.extend schema library).procedureAt (library.environment.signatures.length + 1) =
      body.procedureEntry schema := by simp only [extend, RoutineLibrary.nextProcedure, ↓reduceIte]

theorem Body.extend_keeps_entry (body : Body) (schema : StateSchema) (library : RoutineLibrary)
    {id} (earlier : id ≤ library.environment.signatures.length) :
    (body.extend schema library).procedureAt id = library.procedureAt id := by
  have apart : id ≠ library.environment.signatures.length + 1 := by omega
  simp only [extend, RoutineLibrary.nextProcedure, apart, ↓reduceIte]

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
      have returned := (body.total_reached valid covered sound writes locality World.static_fits fit permitted).2.2.1
      rw [← equal] at returned
      change signature.result.Contains (if identity = _ then _ else _)
      simp only [current, ↓reduceIte, ← equal]
      exact singleton_result_contains returned
  · intro identity signature found world worldFits globals fit inputs args
    rcases lookupRoutine_append (earlier := library.environment.signatures) (item := body.signature) found with
      ⟨old, known⟩ | ⟨current, equal⟩
    · have apart : identity ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, apart, ↓reduceIte] using previous.procedures identity signature known world worldFits globals fit inputs args
    · have permitted : ArgumentsFit body.signature.inputTypes inputs := by
        simpa only [← equal, RoutineSignature.inputTypes] using args
      have returned := (body.total_reached valid covered sound writes locality worldFits fit permitted).2
      simpa only [extend, current, ↓reduceIte, ← equal, RoutineSignature.outputTypes] using And.intro returned.1 returned.2.1

theorem Body.extend_localOn (body : Body) {schema : StateSchema} {library : RoutineLibrary}
    (previous : library.environment.LocalOn library.effects) (valid : schema.Valid)
    (covered : body.effects.CoveredBy schema) :
    (body.extend schema library).environment.LocalOn (body.extend schema library).effects := by
  have length : library.environment.signatures.length = library.effects.length := by simp [previous.footprints.1]
  let summary : RoutineEffects := ⟨body.signature, body.effects⟩
  constructor
  · constructor
    · simp [extend, previous.footprints.1]
    · intro identity routine found world globals inputs
      rcases lookupRoutine_append (earlier := library.effects) (item := summary) found with
        ⟨old, known⟩ | ⟨current, rfl⟩
      · have apart : identity ≠ library.environment.signatures.length + 1 := by omega
        simpa only [extend, apart, ↓reduceIte] using previous.footprints.2 identity routine known world globals inputs
      · have current : identity = library.environment.signatures.length + 1 := by omega
        cases kind : body.signature with
        | function => simpa only [extend, current, ↓reduceIte, kind] using changesOnly_refl body.effects.writes globals
        | procedure => simpa only [extend, current, ↓reduceIte, kind] using body.total_changes schema world globals inputs
  · intro identity routine found left right inputs same
    rcases lookupRoutine_append (earlier := library.effects) (item := summary) found with
      ⟨old, known⟩ | ⟨current, rfl⟩
    · have apart : identity ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, apart, ↓reduceIte] using previous.functions identity routine known left right inputs same
    · have current : identity = library.environment.signatures.length + 1 := by omega
      cases kind : body.signature with
      | function =>
        simpa only [extend, current, ↓reduceIte, kind] using
          congrArg (fun value : Return => value.outputs.headD (.integer 0)) (body.total_local .static valid covered inputs same).1
      | procedure => simp only [extend, current, ↓reduceIte, kind]
  · intro identity routine found world left right inputs same
    rcases lookupRoutine_append (earlier := library.effects) (item := summary) found with
      ⟨old, known⟩ | ⟨current, rfl⟩
    · have apart : identity ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, apart, ↓reduceIte] using previous.procedures identity routine known world left right inputs same
    · have current : identity = library.environment.signatures.length + 1 := by omega
      cases kind : body.signature with
      | function => simpa only [extend, current, ↓reduceIte, kind] using And.intro (rfl : ([] : List ScalarFunctions.Value) = []) same
      | procedure =>
        have agree := body.total_local world valid covered inputs same
        simpa only [extend, current, ↓reduceIte, kind] using
          And.intro (congrArg Return.outputs agree.1) agree.2

end Silver.ScalarFunctions.Occurrence.Mixed.PackageBody
