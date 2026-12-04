module

public import Silver.ScalarCallReachedComparisons
public import Silver.ScalarCallReadEffects
public import Silver.ScalarReadEffectsNative
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarReadEffects SourceBridge

/-- The discriminant is part of the native result even when its cursor is zero.
The mixed source reading retains the original Boolean term and all its call sites. -/
structure Result where
  count : Nat
  value : ConditionResult
  reads : ReadEffect

def invalid (facts : ActiveFlow) : Result := ⟨facts.count, invalidCondition facts, noReads⟩

def effects (ctx : ReadEffects.Context) (reading : ConditionReading) : ReadEffect :=
  ReadEffects.complete ctx (.boolean reading.original.value.term) reading.original.value.entries

def accepted (ctx : ReadEffects.Context) (count : Nat) (reading : ConditionReading) : Result :=
  ⟨count, reading.result, effects ctx reading⟩

def project (ctx : ReadEffects.Context) (facts : ActiveFlow) : Option ConditionReading → Result
  | none => invalid facts
  | some reading => accepted ctx facts.count reading

/-- The physical tail may invalidate a refined branch of the accumulated left
operand. The outer Condition_Model checks its cursor and restores the entry flow. -/
def TailResult (ctx : ReadEffects.Context) (count : Nat) (raw : Result) : Option ConditionReading → Prop
  | none => ∃ failed : ActiveFlow, raw = invalid failed
  | some reading => raw = accepted ctx count reading

private theorem regroup (a b c d : ReadEffect) :
    unionReads (unionReads a b) (unionReads c d) = unionReads (unionReads a c) (unionReads b d) := by
  rw [unionReads_assoc, ← unionReads_assoc b c d, unionReads_comm b c, unionReads_assoc c b d, ← unionReads_assoc]

theorem effects_join (ctx : ReadEffects.Context) (left right : ConditionReading) (op : ChainKind) (incoming : ActiveFlow) :
    effects ctx (left.join right op incoming) = unionReads (effects ctx left) (effects ctx right) := by
  cases op <;> simp only [effects, ConditionReading.join, Parsed.binary, logicalTerm,
    ReadEffects.complete, ReadEffects.actual, ReadEffects.boolean, List.map_append, ReadEffects.collect,
    collectReads_append] <;> apply regroup

theorem effects_comparison (ctx : ReadEffects.Context) (left right : ConditionReading) (different : Bool) (facts : ActiveFlow) :
    effects ctx (left.comparison right different facts) = unionReads (effects ctx left) (effects ctx right) := by
  simp only [effects, ConditionReading.comparison, Parsed.binary, ReadEffects.complete, ReadEffects.actual,
    ReadEffects.boolean, List.map_append, ReadEffects.collect, collectReads_append]
  apply regroup

theorem effects_scalar (ctx : ReadEffects.Context) (op : Integer.Comparison) (left right : Parsed IntegerOperand)
    (yes no : ActiveFlow) :
    effects ctx ⟨left.binary (.scalarCompare op) right, yes, no⟩ =
      unionReads (ReadEffects.complete ctx (.integer left.value.term) left.value.entries)
        (ReadEffects.complete ctx (.integer right.value.term) right.value.entries) := by
  simp only [effects, Parsed.binary, ReadEffects.complete, ReadEffects.actual, ReadEffects.boolean,
    List.map_append, ReadEffects.collect, collectReads_append]
  apply regroup

theorem effects_negated (ctx : ReadEffects.Context) (r : ConditionReading) : effects ctx r.negated = effects ctx r := rfl

theorem effects_grouped (ctx : ReadEffects.Context) (r : ConditionReading) (close : Nat) :
    effects ctx (r.grouped close) = effects ctx r := rfl

/-- Only fixed variables and function application occur in the ghost wrapper.
Each argument has a read-effect type and a single unambiguous Ada primary. -/
inductive UnionArg | left | right

def UnionArg.render : UnionArg → List String
  | .left => ["left"]
  | .right => ["right"]

def UnionArg.eval (left right : ReadEffect) : UnionArg → ReadEffect
  | .left => left
  | .right => right

structure UnionBody where
  first : UnionArg
  second : UnionArg

def UnionBody.render (body : UnionBody) : List String :=
  ["scalar_expressions", ".", "union_reads", "("] ++ body.first.render ++ [","] ++ body.second.render ++ [")"]

def UnionBody.eval (body : UnionBody) (left right : ReadEffect) : ReadEffect :=
  ScalarReadEffects.Native.unionBody.eval {left := body.first.eval left right, right := body.second.eval left right}

def modelUnionBody : UnionBody := ⟨.left, .right⟩

theorem model_union_reads (left right : ReadEffect) : modelUnionBody.eval left right = unionReads left right :=
  ScalarReadEffects.Native.union_meaning left right

def modelUnionHeader := expectedTokens
  "(Catalog : Function_Catalog; Watch : Watched_Object; Left, Right : Scalar_Expressions.Read_Effect) return Scalar_Expressions.Read_Effect"

def modelUnionAspects := expectedTokens
  "with Ghost => Static, Global => null, Post => Model_Union_Reads'Result = Scalar_Expressions.Union_Reads (Left, Right) and then (if Valid_Read_Effect (Catalog, Watch, Left) and then Valid_Read_Effect (Catalog, Watch, Right) then Valid_Read_Effect (Catalog, Watch, Model_Union_Reads'Result))"

structure UnionChecked (tokens : List String) : Prop where
  header : functionHeader "model_union_reads" "is" tokens = some modelUnionHeader
  body : expressionDeclaration "model_union_reads" tokens = some (modelUnionBody.render, modelUnionAspects)

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative

