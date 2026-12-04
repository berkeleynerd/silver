module

public import Silver.PredicateNativeSizing

@[expose] public section

namespace Silver.Predicate.Native.Workers
open Silver.SourceBridge

/-- Observable procedure outputs. The out buffer supplies its fixed extent;
Initials and Incoming retain their distinct immutable input roles. -/
structure Outputs where
  primary : Source → Context → Nat → ActiveFlow → Nat → ArrayBindings.Initials → ConditionResult
  booleanFactor : Source → Context → Nat → ActiveFlow → Nat → ArrayBindings.Initials → ConditionResult
  booleanRelation : Source → Context → Nat → ActiveFlow → Nat → ArrayBindings.Initials → ConditionResult
  relation : Source → Context → Nat → ActiveFlow → Nat → ArrayBindings.Initials → ConditionResult
  condition : Source → Context → Nat → ActiveFlow → Nat → ArrayBindings.Initials → ConditionResult
  chain : Source → Context → ConditionResult → ActiveFlow → ArrayBindings.Initials → Nat → ConditionResult

def primaryRhs : Expr .condition :=
  .callPrimary (.variable "text") (.variable "context") (.variable "position") (.variable "facts") (.variable "initials")

def booleanFactorRhs : Expr .condition :=
  .callBooleanFactor (.variable "text") (.variable "context") (.variable "position") (.variable "facts") (.variable "initials")

def booleanRelationRhs : Expr .condition :=
  .callBooleanRelation (.variable "text") (.variable "context") (.variable "position") (.variable "facts") (.variable "initials")

def relationRhs : Expr .condition :=
  .callRelation (.variable "text") (.variable "context") (.variable "position") (.variable "facts") (.variable "initials")

def conditionRhs : Expr .condition := conditionBody

def chainRhs : Expr .condition :=
  .callTail (.variable "text") (.variable "context") (.old (.variable "result"))
    (.chain .shortAnd) (.truth false) (.variable "initials") (.variable "incoming") (.variable "original_start")

abbrev InputDomain := Source → Context → Nat → ActiveFlow → Prop
abbrev ChainDomain := Source → Context → ConditionResult → ActiveFlow → Nat → Prop

/-- Exact Static postcondition equations on the native precondition domains.
ValidInitials interprets the fixed Element_Array type, separately from Ada Pre;
no source-allocated or initialized-prefix restriction is imposed. -/
structure Refinement (legal : InputDomain) (chainLegal : ChainDomain)
    (calls : Native.Calls) (outputs : Outputs) : Prop where
  primary : ∀ text context position facts count initials, legal text context position facts → ArrayBindings.ValidInitials initials → count = facts.count →
    outputs.primary text context position facts count initials =
      primaryRhs.eval calls ({text, context, position, facts, initials} : Inputs).locals
  booleanFactor : ∀ text context position facts count initials, legal text context position facts → ArrayBindings.ValidInitials initials → count = facts.count →
    outputs.booleanFactor text context position facts count initials =
      booleanFactorRhs.eval calls ({text, context, position, facts, initials} : Inputs).locals
  booleanRelation : ∀ text context position facts count initials, legal text context position facts → ArrayBindings.ValidInitials initials → count = facts.count →
    outputs.booleanRelation text context position facts count initials =
      booleanRelationRhs.eval calls ({text, context, position, facts, initials} : Inputs).locals
  relation : ∀ text context position facts count initials, legal text context position facts → ArrayBindings.ValidInitials initials → count = facts.count →
    outputs.relation text context position facts count initials =
      relationRhs.eval calls ({text, context, position, facts, initials} : Inputs).locals
  condition : ∀ text context position facts count initials, legal text context position facts → ArrayBindings.ValidInitials initials → count = facts.count →
    outputs.condition text context position facts count initials =
      conditionRhs.eval calls ({text, context, position, facts, initials} : Inputs).locals
  chain : ∀ text context result incoming initials originalStart, chainLegal text context result incoming originalStart → ArrayBindings.ValidInitials initials →
    outputs.chain text context result incoming initials originalStart =
      chainRhs.eval calls ({text, context, result, incoming, initials, originalStart} : Inputs).locals

def observe (calls : Native.Calls) (outputs : Outputs) : Native.Calls :=
  {calls with condition := fun text context position facts initials =>
    outputs.condition text context position facts facts.count initials}

theorem condition_refines {legal chainLegal calls outputs}
    (verified : Refinement legal chainLegal calls outputs)
    {text context position facts initials} (allowed : legal text context position facts) (iv : ArrayBindings.ValidInitials initials) :
    (observe calls outputs).condition text context position facts initials = calls.model text context position facts initials :=
  verified.condition text context position facts facts.count initials allowed iv rfl

theorem primary_refines {legal chainLegal calls outputs}
    (verified : Refinement legal chainLegal calls outputs)
    {text context position facts count initials} (allowed : legal text context position facts) (iv : ArrayBindings.ValidInitials initials) (same : count = facts.count) :
    outputs.primary text context position facts count initials = calls.primary text context position facts initials :=
  verified.primary text context position facts count initials allowed iv same

theorem booleanFactor_refines {legal chainLegal calls outputs}
    (verified : Refinement legal chainLegal calls outputs)
    {text context position facts count initials} (allowed : legal text context position facts) (iv : ArrayBindings.ValidInitials initials) (same : count = facts.count) :
    outputs.booleanFactor text context position facts count initials = calls.booleanFactor text context position facts initials :=
  verified.booleanFactor text context position facts count initials allowed iv same

theorem booleanRelation_refines {legal chainLegal calls outputs}
    (verified : Refinement legal chainLegal calls outputs)
    {text context position facts count initials} (allowed : legal text context position facts) (iv : ArrayBindings.ValidInitials initials) (same : count = facts.count) :
    outputs.booleanRelation text context position facts count initials = calls.booleanRelation text context position facts initials :=
  verified.booleanRelation text context position facts count initials allowed iv same

theorem relation_refines {legal chainLegal calls outputs}
    (verified : Refinement legal chainLegal calls outputs)
    {text context position facts count initials} (allowed : legal text context position facts) (iv : ArrayBindings.ValidInitials initials) (same : count = facts.count) :
    outputs.relation text context position facts count initials = calls.relation text context position facts initials :=
  verified.relation text context position facts count initials allowed iv same

theorem chain_refines {legal chainLegal calls outputs}
    (verified : Refinement legal chainLegal calls outputs)
    {text context result incoming initials originalStart} (allowed : chainLegal text context result incoming originalStart) (iv : ArrayBindings.ValidInitials initials) :
    outputs.chain text context result incoming initials originalStart = calls.tail text context result .shortAnd false initials incoming originalStart :=
  verified.chain text context result incoming initials originalStart allowed iv

def modelOutputs (calls : Native.Calls) : Outputs where
  primary text context position facts _ initials := calls.primary text context position facts initials
  booleanFactor text context position facts _ initials := calls.booleanFactor text context position facts initials
  booleanRelation text context position facts _ initials := calls.booleanRelation text context position facts initials
  relation text context position facts _ initials := calls.relation text context position facts initials
  condition text context position facts _ initials := calls.model text context position facts initials
  chain text context result incoming initials originalStart := calls.tail text context result .shortAnd false initials incoming originalStart

theorem model_refinement (legal : InputDomain) (chainLegal : ChainDomain) (calls : Native.Calls) :
    Refinement legal chainLegal calls (modelOutputs calls) := by
  constructor <;> intros <;> rfl

/-! These parameterized, value-only refinements remain mathematical
specializations. Current physical contracts, including read effects, catalogue
and policy, are checked by `ConditionNative.Workers` and its authoritative
source facade; obsolete procedure-header assertions are not retained here. -/

end Silver.Predicate.Native.Workers
