module

public import Silver.ScalarExpressionFunctionBody
public import Silver.PackageSharedCallSafety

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

structure Environment where
  functions : ExpressionFunctions.Prefix
  procedures : ScalarProcedures.Environment
  library : RoutineLibrary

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

theorem Runtime.Agrees.write {cells left right} (same : Runtime.Agrees cells left right)
    (layout : FrameLayout) (target : Target) (value : ScalarFunctions.Value) :
    (left.write layout target value).Agrees cells (right.write layout target value) :=
  ⟨same.shared.write _ _, same.values, same.input, same.inputValid, same.effects⟩

theorem Runtime.Agrees.emit {cells left right} (same : Runtime.Agrees cells left right)
    (effect : Sequence.Effect) : (left.emit effect).Agrees cells (right.emit effect) :=
  ⟨same.shared, same.values, same.input, same.inputValid, congrArg (fun es => es ++ [effect]) same.effects⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Statements
