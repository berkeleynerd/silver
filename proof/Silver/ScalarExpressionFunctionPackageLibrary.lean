module

public import Silver.ScalarExpressionFunctionBody
public import Silver.PackageMetadataSemantics

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Packages Occurrence

def PackageFunction.effects (f : PackageFunction) : Effects := ⟨f.reads, []⟩

/-- Decode the same private scalar cells used by the existing closed package
invocation. All other cells come from its established schema initial state. -/
def PackageFunction.captured (f : PackageFunction) (schema : StateSchema) (globals : Frame) : Frame :=
  let selected := f.effects.captureSchema schema
  loadSchema (initialState schema) selected (schemaValues selected globals)

theorem PackageFunction.captured_agrees (f : PackageFunction) (schema : StateSchema) {left right : Frame}
    (same : EqualOn f.reads left right) : f.captured schema right = f.captured schema left := by
  unfold captured
  apply congrArg (loadSchema (initialState schema) (f.effects.captureSchema schema))
  apply List.map_congr_left
  intro item member
  have observed := ((f.effects.mem_captureSchema schema item).mp member).2
  exact same item.cell (observed.elim id (fun impossible => False.elim (List.not_mem_nil impossible)))

theorem PackageFunction.captured_reads (f : PackageFunction) {schema : StateSchema} (valid : schema.Valid)
    (covered : f.effects.CoveredBy schema) (frame : Frame) : EqualOn f.reads frame (f.captured schema frame) := by
  apply (loadSchema_equal (StateSchema.filter_valid valid _) (initialState schema) frame).mono
  intro cell member
  exact (f.effects.captureSchema_cells covered cell).mpr (Or.inl member)

/-- The ordinary shared library has total functions on raw frames and argument
lists. This extension reads only the stored private cells on that raw domain.
Its behavior on fitting source calls is identified separately below. -/
def PackageFunction.total (f : PackageFunction) (schema : StateSchema) (globals : Frame) (inputs : List Value) : Value :=
  (f.run (f.captured schema globals) inputs).getD (.integer 0)

theorem PackageFunction.total_reached {f : PackageFunction} {schema : StateSchema} (valid : schema.Valid)
    (covered : f.effects.CoveredBy schema) (localOn : f.LocalOn schema)
    (sound : ∀ frame, schema.Fits frame → ∀ allowed, (f.atFrame frame).Sound allowed)
    {globals inputs} (fit : schema.Fits globals) (arguments : ArgumentsFit f.signature.formals inputs) :
    f.run globals inputs = some (f.total schema globals inputs) ∧
      f.signature.result.Contains (f.total schema globals inputs) := by
  obtain ⟨value, actual, returned⟩ := sound globals fit (fun _ => True)
    (scalarState Initializers.emptyFrame) trivial inputs arguments
  change f.run globals inputs = some value at actual
  have captured := localOn globals (f.captured schema globals) fit (capturedEntry_fits valid f.effects fit)
    inputs arguments (f.captured_reads valid covered globals)
  have total : f.total schema globals inputs = value := by rw [PackageFunction.total, ← captured, actual]; rfl
  exact ⟨total.symm ▸ actual, total.symm ▸ returned⟩

theorem PackageFunction.source_effects_covered {info : PackageBindings.Metadata} {routine : PackageBindings.Routine}
    {f : PackageFunction} (reads : f.reads = (routine.effects info).reads) : f.effects.CoveredBy info.stateSchema := by
  intro cell observed
  apply routine.effects_covered info cell
  left
  rw [← reads]
  exact observed.elim id (fun absent => False.elim (List.not_mem_nil absent))

/-- Add the expression result at the next ordinary one-based routine identity.
Procedure entries keep the existing no-write/no-output response at this
function slot. Earlier functions and procedures keep their original behavior. -/
def PackageFunction.extend (f : PackageFunction) (schema : StateSchema) (library : RoutineLibrary) : RoutineLibrary :=
  let previous := library.environment
  let next := previous.signatures.length + 1
  let environment : SharedEnvironment := {
    signatures := previous.signatures ++ [.function f.signature]
    functions := fun id globals inputs =>
      if id = next then f.total schema globals inputs else previous.functions id globals inputs
    procedures := fun id world globals inputs =>
      if id = next then (globals, []) else previous.procedures id world globals inputs }
  ⟨environment, library.effects ++ [⟨.function f.signature, f.effects⟩], library.nextProcedure none⟩

theorem PackageFunction.extend_previous (f : PackageFunction) (schema : StateSchema) (library : RoutineLibrary)
    {id : Nat} (earlier : id ≤ library.environment.signatures.length) (world : ScalarProcedures.World) (globals : Frame) (inputs : List Value) :
    (f.extend schema library).environment.functions id globals inputs = library.environment.functions id globals inputs ∧
      (f.extend schema library).environment.procedures id world globals inputs = library.environment.procedures id world globals inputs := by
  have apart : id ≠ library.environment.signatures.length + 1 := by omega
  simp only [extend, apart, ↓reduceIte, and_self]

theorem PackageFunction.extend_reached {f : PackageFunction} {schema : StateSchema} (library : RoutineLibrary)
    (valid : schema.Valid) (covered : f.effects.CoveredBy schema) (localOn : f.LocalOn schema)
    (sound : ∀ frame, schema.Fits frame → ∀ allowed, (f.atFrame frame).Sound allowed)
    {globals inputs} (fit : schema.Fits globals) (args : ArgumentsFit f.signature.formals inputs) :
    let id := library.environment.signatures.length + 1
    let value := (f.extend schema library).environment.functions id globals inputs
    f.run globals inputs = some value ∧ f.signature.result.Contains value := by
  simpa only [extend, ↓reduceIte] using total_reached valid covered localOn sound fit args

theorem PackageFunction.extend_typed {f : PackageFunction} {schema : StateSchema} {library : RoutineLibrary}
    (typed : library.environment.Typed schema) (valid : schema.Valid) (covered : f.effects.CoveredBy schema)
    (localOn : f.LocalOn schema) (sound : ∀ frame, schema.Fits frame → ∀ allowed, (f.atFrame frame).Sound allowed) :
    (f.extend schema library).environment.Typed schema := by
  constructor
  · intro id signature found globals fit inputs args
    rcases lookupRoutine_append (earlier := library.environment.signatures) (item := .function f.signature) found with
      ⟨old, previous⟩ | ⟨current, equal⟩
    · have different : id ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, different, ↓reduceIte] using typed.functions id signature previous globals fit inputs args
    · cases equal
      simpa only [extend, current, ↓reduceIte] using (total_reached valid covered localOn sound fit args).2
  · intro id signature found world worldFits globals fit inputs args
    rcases lookupRoutine_append (earlier := library.environment.signatures) (item := .function f.signature) found with
      ⟨old, previous⟩ | ⟨_, impossible⟩
    · have different : id ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, different, ↓reduceIte] using typed.procedures id signature previous world worldFits globals fit inputs args
    · contradiction

theorem PackageFunction.extend_localOn (f : PackageFunction) (schema : StateSchema) {library : RoutineLibrary}
    (prior : library.environment.LocalOn library.effects) :
    (f.extend schema library).environment.LocalOn (f.extend schema library).effects := by
  have length : library.environment.signatures.length = library.effects.length := by simp [prior.footprints.1]
  let summary : RoutineEffects := ⟨.function f.signature, f.effects⟩
  constructor
  · constructor
    · simp [extend, prior.footprints.1]
    · intro id routine found world globals inputs
      rcases lookupRoutine_append (earlier := library.effects) (item := summary) found with
        ⟨old, known⟩ | ⟨current, rfl⟩
      · have apart : id ≠ library.environment.signatures.length + 1 := by omega
        simpa only [extend, apart, ↓reduceIte] using prior.footprints.2 id routine known world globals inputs
      · have next : id = library.environment.signatures.length + 1 := by omega
        simpa only [extend, next, ↓reduceIte] using changesOnly_refl summary.effects.writes globals
  · intro id routine found left right inputs same
    rcases lookupRoutine_append (earlier := library.effects) (item := summary) found with
      ⟨old, known⟩ | ⟨current, rfl⟩
    · have apart : id ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, apart, ↓reduceIte] using prior.functions id routine known left right inputs same
    · have next : id = library.environment.signatures.length + 1 := by omega
      have reads : EqualOn f.reads left right := by simpa only [summary, effects, Effects.cells, List.append_nil] using same
      simp only [extend, next, ↓reduceIte, total, f.captured_agrees schema reads]
  · intro id routine found world left right inputs same
    rcases lookupRoutine_append (earlier := library.effects) (item := summary) found with
      ⟨old, known⟩ | ⟨current, rfl⟩
    · have apart : id ≠ library.environment.signatures.length + 1 := by omega
      simpa only [extend, apart, ↓reduceIte] using prior.procedures id routine known world left right inputs same
    · have next : id = library.environment.signatures.length + 1 := by omega
      simpa only [extend, next, ↓reduceIte] using And.intro (rfl : ([] : List Value) = []) same

end Silver.ScalarFunctions.ExpressionFunctions
