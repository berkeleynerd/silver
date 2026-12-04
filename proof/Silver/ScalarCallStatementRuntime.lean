module

public import Silver.ScalarExpressionFunctionBody
public import Silver.PackageSharedCallSafety
public import Silver.ScalarLocalProcedureTable

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Statements
open Predicate Packages

structure Runtime where
  shared : SharedState
  values : Bindings.Values
  input : Source
  inputValid : Bool
  effects : List Sequence.Effect := []

def Runtime.state (s : Runtime) (layout : FrameLayout) : State :=
  ⟨s.values, s.input, s.inputValid, (s.shared.view layout).integers, (s.shared.view layout).booleans⟩

structure Runtime.Fits (s : Runtime) (ctx : ParseContext) (layout : FrameLayout)
    (schema : StateSchema) (flow : Flow) : Prop where
  globals : schema.Fits s.shared.globals
  declared : Integer.Fits ctx.analysis.declared (s.shared.view layout).integers
  strings : Bindings.Fits ctx.names.shape s.input s.values
  allowed : flow.Allows s.inputValid s.input.length (s.effects.contains .reject) (s.shared.view layout).integers
  effects : ∀ effect ∈ s.effects, effect.Valid

def Runtime.world (s : Runtime) : ScalarProcedures.World := ⟨s.input, s.inputValid⟩

theorem Runtime.Fits.world {s : Runtime} {ctx layout schema flow} (fits : s.Fits ctx layout schema flow)
    (bounded : flow.path.Bounded) : s.world.Fits :=
  ScalarProcedures.World.fits_of_path bounded fits.allowed.1

/-- Initializers and leading out assignments have already established the
callee stores. Enter its ordinary statements with the actual argument world. -/
def Runtime.enterProcedure (s : Runtime) (world : ScalarProcedures.World) : Runtime :=
  {s with input := world.input, inputValid := world.valid, effects := []}

theorem Runtime.Fits.enterProcedure {s : Runtime} {ctx layout schema flow}
    (fits : s.Fits ctx layout schema flow) (empty : ctx.names = [])
    {world : ScalarProcedures.World} (permitted : world.Fits) :
    (s.enterProcedure world).Fits ctx layout schema {flow with path := PathFacts.Context.initial maxSourceLength} := by
  refine ⟨fits.globals, fits.declared, ?_, ⟨permitted, fits.allowed.2⟩, by simp [Runtime.enterProcedure]⟩
  intro index info found
  simp [empty, Bindings.BindingEnvironment.shape, Bindings.BindingEnvironment.get] at found

structure Environment where
  functions : ExpressionFunctions.Prefix
  procedures : ScalarProcedures.LocalTable
  library : RoutineLibrary

def Runtime.finishProcedure (s : Runtime) (shared : SharedState) (result : ScalarProcedures.Return) : Runtime :=
  {s with shared, effects := s.effects ++ result.events}

def Runtime.write (s : Runtime) (layout : FrameLayout) (target : Target) (value : ScalarFunctions.Value) : Runtime :=
  {s with shared := s.shared.write (layout.place (ScalarProcedures.targetCell target)) value}

def Runtime.emit (s : Runtime) (effect : Sequence.Effect) : Runtime :=
  {s with effects := s.effects ++ [effect]}

structure Runtime.Agrees (cells : List Cell) (left right : Runtime) : Prop where
  shared : SharedAgreement cells left.shared right.shared
  values : right.values = left.values
  input : right.input = left.input
  inputValid : right.inputValid = left.inputValid
  effects : right.effects = left.effects

theorem Runtime.Agrees.world {cells left right} (same : Runtime.Agrees cells left right) :
    right.world = left.world := by
  simp only [Runtime.world, same.input, same.inputValid]

theorem Runtime.Agrees.enterProcedure {cells left right} (same : Runtime.Agrees cells left right)
    (world : ScalarProcedures.World) :
    (left.enterProcedure world).Agrees cells (right.enterProcedure world) :=
  ⟨same.shared, same.values, rfl, rfl, rfl⟩

theorem Runtime.Agrees.write {cells left right} (same : Runtime.Agrees cells left right)
    (layout : FrameLayout) (target : Target) (value : ScalarFunctions.Value) :
    (left.write layout target value).Agrees cells (right.write layout target value) :=
  ⟨same.shared.write _ _, same.values, same.input, same.inputValid, same.effects⟩

theorem Runtime.Agrees.emit {cells left right} (same : Runtime.Agrees cells left right)
    (effect : Sequence.Effect) : (left.emit effect).Agrees cells (right.emit effect) :=
  ⟨same.shared, same.values, same.input, same.inputValid, congrArg (fun es => es ++ [effect]) same.effects⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Statements
