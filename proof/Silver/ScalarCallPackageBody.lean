module

public import Silver.ScalarCallConditionalLocality
public import Silver.ScalarExpressionFunctionPackageMixedPrefix

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.PackageBody
open Packages

/-- The original ordinary routine interpreter supplies this partial result.
Its full-domain safety, writes and locality are proved from the source body
before it is installed in the existing total package dispatch table. -/
structure Body where
  signature : RoutineSignature
  effects : Effects
  run : Frame → List ScalarFunctions.Value → Option (Frame × List ScalarFunctions.Value)

def Body.Sound (body : Body) (schema : StateSchema) : Prop :=
  ∀ globals, schema.Fits globals → ∀ inputs, ArgumentsFit body.signature.inputTypes inputs →
    ∃ out values, body.run globals inputs = some (out, values) ∧ schema.Fits out ∧
      ArgumentsFit body.signature.outputTypes values

def Body.WriteFrame (body : Body) : Prop :=
  ∀ globals inputs out values, body.run globals inputs = some (out, values) →
    ChangesOnly body.effects.writes globals out

def Body.LocalOn (body : Body) (schema : StateSchema) : Prop :=
  ∀ left right, schema.Fits left → schema.Fits right → ∀ inputs,
    ArgumentsFit body.signature.inputTypes inputs → EqualOn body.effects.cells left right →
    ∀ a av b bv, body.run left inputs = some (a, av) → body.run right inputs = some (b, bv) →
      bv = av ∧ EqualOn body.effects.cells a b

def Body.captured (body : Body) (schema : StateSchema) (globals : Frame) : Frame :=
  loadSchema (initialState schema) (body.effects.captureSchema schema)
    (schemaValues (body.effects.captureSchema schema) globals)

theorem Body.captured_agrees (body : Body) (schema : StateSchema) {left right : Frame}
    (same : EqualOn body.effects.cells left right) : body.captured schema right = body.captured schema left := by
  unfold captured
  apply congrArg (loadSchema (initialState schema) (body.effects.captureSchema schema))
  apply List.map_congr_left
  intro item member
  exact same item.cell ((Effects.mem_cells _ _).mpr ((body.effects.mem_captureSchema schema item).mp member).2)

def Body.total (body : Body) (schema : StateSchema) (globals : Frame) (inputs : List ScalarFunctions.Value) : Frame × List ScalarFunctions.Value :=
  let captured := body.captured schema globals
  let result := (body.run captured inputs).getD (captured, [])
  (loadSchema globals (body.effects.writeSchema schema)
    (schemaValues (body.effects.writeSchema schema) result.1), result.2)

theorem Body.total_changes (body : Body) (schema : StateSchema) (globals : Frame) (inputs : List ScalarFunctions.Value) :
    ChangesOnly body.effects.writes globals (body.total schema globals inputs).1 := by
  apply changesOnly_mono _ (loadSchema_changes globals (body.effects.writeSchema schema) _)
  intro cell member
  obtain ⟨item, selected, rfl⟩ := List.mem_map.mp member
  exact List.contains_iff_mem.mp (List.mem_filter.mp selected).2

/-- Equal captures make the internal evaluation identical even for raw invalid
arguments. Copying only declared writes preserves all other observed globals. -/
theorem Body.total_local (body : Body) {schema : StateSchema} (valid : schema.Valid)
    (covered : body.effects.CoveredBy schema) {left right : Frame} (inputs : List ScalarFunctions.Value)
    (same : EqualOn body.effects.cells left right) :
    (body.total schema right inputs).2 = (body.total schema left inputs).2 ∧
      EqualOn body.effects.cells (body.total schema left inputs).1 (body.total schema right inputs).1 := by
  have captured := body.captured_agrees schema same
  have writeValid : (body.effects.writeSchema schema).Valid := StateSchema.filter_valid valid _
  constructor
  · simp only [total, captured]
  · intro cell member
    by_cases written : cell ∈ body.effects.writes
    · have observed := (body.effects.writeSchema_cells covered cell).mpr written
      let result := (body.run (body.captured schema left) inputs).getD (body.captured schema left, [])
      change readCell (loadSchema right _ _) cell = readCell (loadSchema left _ _) cell
      rw [captured]
      exact (loadSchema_equal writeValid right result.1 cell observed).trans
        (loadSchema_equal writeValid left result.1 cell observed).symm
    · exact ((body.total_changes schema right inputs) cell written).trans
        ((same cell member).trans ((body.total_changes schema left inputs) cell written).symm)

/-- On every fitting source invocation the total dispatch adapter returns the
actual interpreter result. The default is used only outside that proved domain. -/
theorem Body.total_reached {body : Body} {schema : StateSchema}
    (valid : schema.Valid) (covered : body.effects.CoveredBy schema)
    (sound : body.Sound schema) (writes : body.WriteFrame) (locality : body.LocalOn schema)
    {globals inputs} (fit : schema.Fits globals) (args : ArgumentsFit body.signature.inputTypes inputs) :
    body.run globals inputs = some (body.total schema globals inputs) ∧
      schema.Fits (body.total schema globals inputs).1 ∧
      ArgumentsFit body.signature.outputTypes (body.total schema globals inputs).2 := by
  obtain ⟨out, values, ran, outFit, outputsFit⟩ := sound globals fit inputs args
  have capturedFit := capturedEntry_fits valid body.effects fit
  obtain ⟨capturedOut, capturedValues, capturedRun, _, _⟩ :=
    sound (body.captured schema globals) capturedFit inputs args
  have capturedSame : EqualOn body.effects.cells globals (body.captured schema globals) := by
    apply (loadSchema_equal (StateSchema.filter_valid valid _) (initialState schema) globals).mono
    intro cell member
    exact (body.effects.captureSchema_cells covered cell).mpr ((Effects.mem_cells _ _).mp member)
  obtain ⟨sameValues, sameWrites⟩ := locality globals (body.captured schema globals) fit capturedFit
    inputs args capturedSame out values capturedOut capturedValues ran capturedRun
  have returned := loadSchema_equal (schema := body.effects.writeSchema schema) (StateSchema.filter_valid valid _)
    globals capturedOut
  have copyChanged := loadSchema_changes globals (body.effects.writeSchema schema)
    (schemaValues (body.effects.writeSchema schema) capturedOut)
  have originalChanged := writes globals inputs out values ran
  have sameFrame : loadSchema globals (body.effects.writeSchema schema)
      (schemaValues (body.effects.writeSchema schema) capturedOut) = out := by
    apply frame_ext
    intro cell
    by_cases written : cell ∈ body.effects.writes
    · exact (returned cell ((body.effects.writeSchema_cells covered cell).mpr written)).trans
        (sameWrites cell ((Effects.mem_cells _ _).mpr (Or.inr written)))
    · have absent : cell ∉ (body.effects.writeSchema schema).map StateDeclaration.cell :=
        fun member => written ((body.effects.writeSchema_cells covered cell).mp member)
      exact (copyChanged cell absent).trans (originalChanged cell written).symm
  have total : body.total schema globals inputs = (out, values) := by
    simp only [Body.total, capturedRun, Option.getD_some, sameFrame, sameValues]
  rw [total]
  exact ⟨ran, outFit, outputsFit⟩

end Silver.ScalarFunctions.Occurrence.Mixed.PackageBody
