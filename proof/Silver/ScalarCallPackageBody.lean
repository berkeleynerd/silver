module

public import Silver.PackageDefinitions
public import Silver.PackageInterfaces
public import Silver.ScalarProcedureInvocation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.PackageBody
open Packages
open ScalarProcedures (World Return)

/-- The original ordinary routine interpreter supplies this partial result.
Its full-domain safety, writes and locality are proved from the source body
before it is installed in the existing total package dispatch table. -/
structure Body where
  signature : RoutineSignature
  effects : Effects
  summary : ProcedureEffects.Summary
  run : World → Frame → List ScalarFunctions.Value → Option (Frame × Return)

def Body.Sound (body : Body) (schema : StateSchema) : Prop :=
  ∀ world, world.Fits → ∀ globals, schema.Fits globals → ∀ inputs, ArgumentsFit body.signature.inputTypes inputs →
    ∃ out returned, body.run world globals inputs = some (out, returned) ∧ schema.Fits out ∧
      returned.Fits body.signature.outputTypes body.summary world

def Body.WriteFrame (body : Body) : Prop :=
  ∀ world globals inputs out result, body.run world globals inputs = some (out, result) →
    ChangesOnly body.effects.writes globals out

def Body.LocalOn (body : Body) (schema : StateSchema) : Prop :=
  ∀ world, world.Fits → ∀ left right, schema.Fits left → schema.Fits right → ∀ inputs,
    ArgumentsFit body.signature.inputTypes inputs → EqualOn body.effects.cells left right →
    ∀ a av b bv, body.run world left inputs = some (a, av) → body.run world right inputs = some (b, bv) →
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

def Body.total (body : Body) (schema : StateSchema) (world : World)
    (globals : Frame) (inputs : List ScalarFunctions.Value) : Frame × Return :=
  let captured := body.captured schema globals
  let result := (body.run world captured inputs).getD (captured, .empty)
  (loadSchema globals (body.effects.writeSchema schema)
    (schemaValues (body.effects.writeSchema schema) result.1), result.2)

theorem Body.total_changes (body : Body) (schema : StateSchema) (world : World) (globals : Frame) (inputs : List ScalarFunctions.Value) :
    ChangesOnly body.effects.writes globals (body.total schema world globals inputs).1 := by
  apply changesOnly_mono _ (loadSchema_changes globals (body.effects.writeSchema schema) _)
  intro cell member
  obtain ⟨item, selected, rfl⟩ := List.mem_map.mp member
  exact List.contains_iff_mem.mp (List.mem_filter.mp selected).2

/-- For one argument world and formal tuple, equal captured cells produce
identical ordered event bytes and output values even outside the fitting
domain. Copy-back changes only the declared writes. -/
theorem Body.total_local (body : Body) (world : World) {schema : StateSchema} (valid : schema.Valid)
    (covered : body.effects.CoveredBy schema) {left right : Frame} (inputs : List ScalarFunctions.Value)
    (same : EqualOn body.effects.cells left right) :
    (body.total schema world right inputs).2 = (body.total schema world left inputs).2 ∧
      EqualOn body.effects.cells (body.total schema world left inputs).1 (body.total schema world right inputs).1 := by
  have captured := body.captured_agrees schema same
  have writeValid : (body.effects.writeSchema schema).Valid := StateSchema.filter_valid valid _
  constructor
  · simp only [total, captured]
  · intro cell member
    by_cases written : cell ∈ body.effects.writes
    · have observed := (body.effects.writeSchema_cells covered cell).mpr written
      let result := (body.run world (body.captured schema left) inputs).getD (body.captured schema left, .empty)
      change readCell (loadSchema right _ _) cell = readCell (loadSchema left _ _) cell
      rw [captured]
      exact (loadSchema_equal writeValid right result.1 cell observed).trans
        (loadSchema_equal writeValid left result.1 cell observed).symm
    · exact ((body.total_changes schema world right inputs) cell written).trans
        ((same cell member).trans ((body.total_changes schema world left inputs) cell written).symm)

/-- On every fitting source invocation the total dispatch adapter returns the
actual interpreter result. The default is used only outside that proved domain. -/
theorem Body.total_reached {body : Body} {schema : StateSchema}
    (valid : schema.Valid) (covered : body.effects.CoveredBy schema)
    (sound : body.Sound schema) (writes : body.WriteFrame) (locality : body.LocalOn schema)
    {world : World} {globals inputs} (permitted : world.Fits) (fit : schema.Fits globals) (args : ArgumentsFit body.signature.inputTypes inputs) :
    body.run world globals inputs = some (body.total schema world globals inputs) ∧
      schema.Fits (body.total schema world globals inputs).1 ∧
      (body.total schema world globals inputs).2.Fits body.signature.outputTypes body.summary world := by
  obtain ⟨out, values, ran, outFit, outputsFit⟩ := sound world permitted globals fit inputs args
  have capturedFit := capturedEntry_fits valid body.effects fit
  obtain ⟨capturedOut, capturedValues, capturedRun, _, _⟩ :=
    sound world permitted (body.captured schema globals) capturedFit inputs args
  have capturedSame : EqualOn body.effects.cells globals (body.captured schema globals) := by
    apply (loadSchema_equal (StateSchema.filter_valid valid _) (initialState schema) globals).mono
    intro cell member
    exact (body.effects.captureSchema_cells covered cell).mpr ((Effects.mem_cells _ _).mp member)
  obtain ⟨sameValues, sameWrites⟩ := locality world permitted globals (body.captured schema globals) fit capturedFit
    inputs args capturedSame out values capturedOut capturedValues ran capturedRun
  have returned := loadSchema_equal (schema := body.effects.writeSchema schema) (StateSchema.filter_valid valid _)
    globals capturedOut
  have copyChanged := loadSchema_changes globals (body.effects.writeSchema schema)
    (schemaValues (body.effects.writeSchema schema) capturedOut)
  have originalChanged := writes world globals inputs out values ran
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
  have total : body.total schema world globals inputs = (out, values) := by
    simp only [Body.total, capturedRun, Option.getD_some, sameFrame, sameValues]
  rw [total]
  exact ⟨ran, outFit, outputsFit⟩

/-- Dispatch preserves failure of the captured evaluator even for a procedure
with no output formals, whose successful tuple can legitimately be empty. -/
def Body.dispatch (body : Body) (schema : StateSchema) (world : World) (globals : Frame)
    (inputs : List ScalarFunctions.Value) : Option (Frame × Return) :=
  (body.run world (body.captured schema globals) inputs).map fun (out, result) =>
    (loadSchema globals (body.effects.writeSchema schema) (schemaValues (body.effects.writeSchema schema) out), result)

theorem Body.dispatch_total {body : Body} {schema world globals inputs result}
    (ran : body.dispatch schema world globals inputs = some result) :
    result = body.total schema world globals inputs := by
  obtain ⟨⟨out, returned⟩, evaluated, rfl⟩ := Option.map_eq_some_iff.mp ran
  simp only [total, evaluated, Option.getD_some]

theorem Body.dispatch_reached {body : Body} {schema : StateSchema} (valid : schema.Valid)
    (covered : body.effects.CoveredBy schema) (sound : body.Sound schema)
    (writes : body.WriteFrame) (locality : body.LocalOn schema)
    {world : World} (permitted : world.Fits) {globals inputs}
    (fit : schema.Fits globals) (args : ArgumentsFit body.signature.inputTypes inputs) :
    ∃ out result, body.dispatch schema world globals inputs = some (out, result) ∧
      body.run world globals inputs = some (out, result) ∧ schema.Fits out ∧
      result.Fits body.signature.outputTypes body.summary world := by
  have reached := body.total_reached valid covered sound writes locality permitted fit args
  obtain ⟨a, av, captured, _, _⟩ := sound world permitted (body.captured schema globals)
    (capturedEntry_fits valid body.effects fit) inputs args
  refine ⟨_, _, ?_, reached⟩
  change body.dispatch schema world globals inputs = some (body.total schema world globals inputs)
  simp only [dispatch, total, captured, Option.map_some, Option.getD_some]

def Body.procedureEntry (body : Body) (schema : StateSchema) : Option ProcedureEntry :=
  match body.signature with
  | .function _ => none
  | .procedure sig => some ⟨sig, body.effects, body.summary, body.dispatch schema⟩

theorem Body.procedureEntry_valid {body : Body} {schema : StateSchema} (valid : schema.Valid)
    (covered : body.effects.CoveredBy schema) (sound : body.Sound schema)
    (writes : body.WriteFrame) (locality : body.LocalOn schema) {entry}
    (found : body.procedureEntry schema = some entry) : entry.Valid schema := by
  cases kind : body.signature with
  | function sig => simp only [procedureEntry, kind, reduceCtorEq] at found
  | procedure sig =>
    rw [procedureEntry, kind] at found
    cases Option.some.inj found
    constructor
    · intro world permitted globals fit inputs args
      obtain ⟨out, result, called, _, fits, contains⟩ := body.dispatch_reached valid covered sound writes locality
        permitted fit (by simpa only [kind, RoutineSignature.inputTypes] using args)
      exact ⟨out, result, called, fits, by simpa only [kind, RoutineSignature.outputTypes] using contains⟩
    · intro world globals inputs out result called
      have actual := congrArg Prod.fst (Body.dispatch_total called)
      change out = (body.total schema world globals inputs).1 at actual
      change ChangesOnly body.effects.writes globals out
      rw [actual]
      exact body.total_changes schema world globals inputs
    · intro world left right inputs same a av b bv lrun rrun
      have first := Body.dispatch_total lrun
      have second := Body.dispatch_total rrun
      have equal := body.total_local world valid covered inputs same
      rw [← first, ← second] at equal
      exact equal

end Silver.ScalarFunctions.Occurrence.Mixed.PackageBody
