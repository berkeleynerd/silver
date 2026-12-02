module

public import Silver.ScalarCallPhysicalLibrary
public import Silver.ScalarFlowWrapperSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource.ScalarForward
open Predicate ScalarReadEffects ScalarExpression ScalarExpression.Native OutputReader

/-- Variables and context selections in the call made by Read_Scalar_In_Flow. -/
inductive Argument : Type → Type where
  | text : Argument Source
  | position : Argument Nat
  | scalarNames : Argument ScalarExpression.Environment
  | maskFirst : Argument Nat
  | maskAfter : Argument Nat
  | arrays : Argument ArrayBindings.Table
  | initials : Argument ArrayBindings.InitializerCells.Storage
  | elaborating : Argument Bool
  | arrayReads : Argument ArrayReadMode
  | facts : Argument ActiveFlow
  | declarationCount : Argument Nat
  | context : Argument ParseContext
  | catalog : Argument Visibility.Catalog
  | watch : Argument WatchedObject

def Argument.render : Argument α → List String
  | .text => ["text"]
  | .position => ["position"]
  | .scalarNames => ["context", ".", "scalar_names"]
  | .maskFirst => ["mask_first"]
  | .maskAfter => ["mask_after"]
  | .arrays => ["context", ".", "array_names"]
  | .initials => ["initials"]
  | .elaborating => ["context", ".", "elaborating"]
  | .arrayReads => ["array_reads"]
  | .facts => ["facts"]
  | .declarationCount => ["context", ".", "declaration_count"]
  | .context => ["context"]
  | .catalog => ["catalog"]
  | .watch => ["watch"]

def Argument.eval (a : Workers.Inputs) (p : Nat) (f : ActiveFlow) : Argument α → α
  | .text => a.text
  | .position => p
  | .scalarNames => a.context.model.scalarNames
  | .maskFirst => a.policy.mask.first
  | .maskAfter => a.policy.mask.after
  | .arrays => a.context.model.arrayTable
  | .initials => a.initials
  | .elaborating => a.context.model.elaborating
  | .arrayReads => a.policy.mode
  | .facts => f
  | .declarationCount => a.context.model.declarationCount
  | .context => a.context.model
  | .catalog => a.catalog
  | .watch => a.policy.watch

structure Call where
  text : Argument Source
  position : Argument Nat
  names : Argument ScalarExpression.Environment
  maskFirst : Argument Nat
  maskAfter : Argument Nat
  arrays : Argument ArrayBindings.Table
  initials : Argument ArrayBindings.InitializerCells.Storage
  elaborating : Argument Bool
  arrayReads : Argument ArrayReadMode
  facts : Argument ActiveFlow
  declarationCount : Argument Nat
  execContext : Argument ParseContext
  catalog : Argument Visibility.Catalog
  watch : Argument WatchedObject

def call : Call :=
  ⟨.text, .position, .scalarNames, .maskFirst, .maskAfter, .arrays, .initials,
   .elaborating, .arrayReads, .facts, .declarationCount, .context, .catalog, .watch⟩

def Call.render (c : Call) : List String :=
  Silver.Expressions.call "read_integer_expression" [
    c.text.render, c.position.render, c.names.render, c.maskFirst.render, c.maskAfter.render,
    ["arrays", "=>"] ++ c.arrays.render, ["initials", "=>"] ++ c.initials.render,
    ["elaborating", "=>"] ++ c.elaborating.render, ["array_reads", "=>"] ++ c.arrayReads.render,
    ["facts", "=>"] ++ c.facts.render, ["declaration_count", "=>"] ++ c.declarationCount.render,
    ["exec_context", "=>"] ++ c.execContext.render, ["catalog", "=>"] ++ c.catalog.render,
    ["watch", "=>"] ++ c.watch.render]

def Call.body (c : Call) : List String := FlowWrappers.scalarOuter c.render

/-- The default for the omitted Allow_Sign is declared by Read_Integer_Expression.
The Ghost overlay declaration and assertion precede this returned call. -/
def Call.eval (c : Call) (w : PhysicalWorkers) (a : Workers.Inputs) (p : Nat) (f : ActiveFlow) : FullResult :=
  let frame : FlatReader.Frame := {
    names := c.names.eval a p f, maskFirst := c.maskFirst.eval a p f, maskAfter := c.maskAfter.eval a p f
    arrays := c.arrays.eval a p f, initials := c.initials.eval a p f, elaborating := c.elaborating.eval a p f
    facts := c.facts.eval a p f, declarationCount := c.declarationCount.eval a p f
    execContext := c.execContext.eval a p f, catalog := c.catalog.eval a p f, watch := c.watch.eval a p f }
  w.integer.expressionAt frame (c.text.eval a p f) (c.position.eval a p f) true (c.arrayReads.eval a p f)

theorem call_render : call.render = FlowWrappers.scalarCall := by decide +kernel

theorem checked_body {tokens : List String} (source : FlowWrappers.Checked tokens) :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_scalar_in_flow" tokens = some call.body := by
  rw [Call.body, call_render]
  exact source.scalarBody

theorem call_result (w : PhysicalWorkers) (a : Workers.Inputs) (p : Nat) (f : ActiveFlow) :
    call.eval w a p f = w.integerAt a f p := rfl

def Call.relationCalls (c : Call) (w : PhysicalWorkers) (file : OriginalFile) (a : Workers.Inputs) : RelationCalls :=
  { w.relationCalls file a with integer := fun _ q f => c.eval w a q f }

theorem call_relations (w : PhysicalWorkers) (file : OriginalFile) (a : Workers.Inputs) :
    call.relationCalls w file a = w.relationCalls file a := rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource.ScalarForward
