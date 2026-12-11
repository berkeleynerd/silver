module

public import Silver.ScalarReadEffects

@[expose] public section

/-! The three small expression bodies use a bounded syntax with explicit
field, comparison, Boolean and aggregate meanings. No textual expression is
interpreted as a value. The imperative helpers are related by their complete
native contracts in ScalarReadEffectsSource. -/
namespace Silver.ScalarReadEffects.Native
open PackageBindings

set_option maxRecDepth 10000

structure Context where
  item : StateDeclaration := {}
  watch : WatchedObject := none
  info : Metadata := {}
  left : ReadEffect := noReads
  right : ReadEffect := noReads
  callee : Nat := 0
  mayRead : StateSet := emptyStateSet
  state : Nat := 0

inductive Test
  | present | sameName | sameKind | leftWatched | rightWatched | leftQueries | rightQueries
  | stateNonzero | mayReadBit | never
  | andThen (left right : Test)
  | eagerOr (left right : Test)
  | group (value : Test)
  deriving DecidableEq, Repr

def Test.render : Test → List String
  | .present => ["object", ".", "present"]
  | .sameName => ["item", ".", "name", "=", "object", ".", "definition"]
  | .sameKind => ["item", ".", "kind", "=", "object", ".", "kind"]
  | .leftWatched => ["left", ".", "watched_object"]
  | .rightWatched => ["right", ".", "watched_object"]
  | .leftQueries => ["left", ".", "queries_validity"]
  | .rightQueries => ["right", ".", "queries_validity"]
  | .never => ["false"]
  | .stateNonzero => ["state", "/=", "0"]
  | .mayReadBit => ["may_read", "(", "state", ")"]
  | .andThen left right => left.render ++ ["and", "then"] ++ right.render
  | .eagerOr left right => left.render ++ ["or"] ++ right.render
  | .group value => ["("] ++ value.render ++ [")"]

def Test.eval (ctx : Context) : Test → Bool
  | .present => ctx.watch.isSome
  | .sameName => decide (ctx.item.name = (ctx.watch.getD ({}, .integer)).1)
  | .sameKind => decide (ctx.item.kind = (ctx.watch.getD ({}, .integer)).2)
  | .leftWatched => ctx.left.watchedObject
  | .rightWatched => ctx.right.watchedObject
  | .leftQueries => ctx.left.queriesValidity
  | .rightQueries => ctx.right.queriesValidity
  | .never => false
  | .stateNonzero => decide (ctx.state ≠ 0)
  | .mayReadBit => ctx.mayRead.get ctx.state
  | .andThen left right => left.eval ctx && right.eval ctx
  | .eagerOr left right => left.eval ctx || right.eval ctx
  | .group value => value.eval ctx

def Test.relation : Test → Bool
  | .present | .sameName | .sameKind | .leftWatched | .rightWatched | .leftQueries | .rightQueries | .never | .stateNonzero
  | .mayReadBit | .group _ => true
  | .andThen _ _ | .eagerOr _ _ => false

def Test.andChain (value : Test) : Bool := value.relation || match value with
  | .andThen _ _ => true
  | _ => false

def Test.orChain (value : Test) : Bool := value.relation || match value with
  | .eagerOr _ _ => true
  | _ => false

def Test.wellFormed : Test → Bool
  | .present | .sameName | .sameKind | .leftWatched | .rightWatched | .leftQueries | .rightQueries | .never | .stateNonzero | .mayReadBit => true
  | .andThen left right => left.andChain && right.relation && left.wellFormed && right.wellFormed
  | .eagerOr left right => left.orChain && right.relation && left.wellFormed && right.wellFormed
  | .group value => value.wellFormed

def matchesBody : Test := .andThen (.andThen .present .sameName) .sameKind
def unionWatch : Test := .eagerOr .leftWatched .rightWatched
def calleeWatch : Test := .andThen .stateNonzero .mayReadBit

inductive Mask
  | left | right | mayRead
  | union (left right : Mask)
  deriving DecidableEq, Repr

def Mask.render : Mask → List String
  | .left => ["left", ".", "state_reads"]
  | .right => ["right", ".", "state_reads"]
  | .mayRead => ["may_read"]
  | .union lhs rhs => ["packages", ".", "union", "("] ++ lhs.render ++ [","] ++ rhs.render ++ [")"]

def Mask.eval (ctx : Context) : Mask → StateSet
  | .left => ctx.left.stateReads
  | .right => ctx.right.stateReads
  | .mayRead => ctx.mayRead
  | .union lhs rhs => stateUnion (lhs.eval ctx) (rhs.eval ctx)

inductive Callees
  | left | right | selected
  | union (left right : Callees)
  deriving DecidableEq, Repr

def Callees.render : Callees → List String
  | .left => ["left", ".", "direct_callees"]
  | .right => ["right", ".", "direct_callees"]
  | .selected => ["(", "packages", ".", "empty_routine_set", "with", "delta", "callee", "=>", "true", ")"]
  | .union lhs rhs => ["packages", ".", "union_callees", "("] ++ lhs.render ++ [","] ++ rhs.render ++ [")"]

def Callees.eval (ctx : Context) : Callees → RoutineSet
  | .left => ctx.left.directCallees
  | .right => ctx.right.directCallees
  | .selected => singleCallee ctx.callee
  | .union lhs rhs => unionCallees (lhs.eval ctx) (rhs.eval ctx)

inductive Effect
  | aggregate (mask : Mask) (watch query : Test) (callees : Callees)
  | localState (body : Effect)
  deriving DecidableEq, Repr

def Effect.render : Effect → List String
  | .aggregate mask watch query callees =>
    ["("] ++ mask.render ++ [","] ++ watch.render ++ [","] ++ query.render ++ [","] ++ callees.render ++ [")"]
  | .localState body => ["declare", "state", ":", "constant", "packages", ".", "state_id", ":=",
      "private_state_of", "(", "info", ",", "watch", ")", ";", "may_read", ":", "constant", "packages", ".",
      "state_set", ":=", "info", ".", "routines", "(", "callee", ")", ".", "may_read", ";", "begin"] ++ body.render

def Effect.eval (ctx : Context) : Effect → ReadEffect
  | .aggregate mask watch query callees => ⟨mask.eval ctx, watch.eval ctx, query.eval ctx, callees.eval ctx⟩
  | .localState body =>
    body.eval {ctx with
      state := privateStateOf ctx.info ctx.watch
      mayRead := (ctx.info.routineAt ctx.callee).mayRead}

def Effect.wellFormed : Effect → Bool
  | .aggregate _ watch query _ => watch.wellFormed && query.wellFormed
  | .localState body => body.wellFormed

def unionBody : Effect := .aggregate (.union .left .right) unionWatch (.eagerOr .leftQueries .rightQueries) (.union .left .right)
def calleeBody : Effect := .localState (.aggregate .mayRead calleeWatch .never .selected)

theorem checked_precedence : matchesBody.wellFormed = true ∧
    unionBody.wellFormed = true ∧ calleeBody.wellFormed = true := by decide

theorem mixed_ungrouped_rejected :
    (Test.andThen .present (.eagerOr .leftWatched .rightWatched)).wellFormed = false ∧
    (Test.eagerOr (.andThen .present .sameName) .sameKind).wellFormed = false := by decide

theorem matches_meaning (item : StateDeclaration) (watch : WatchedObject) :
    matchesBody.eval {item, watch} = stateMatches item watch := by
  cases watch with
  | none => simp [matchesBody, Test.eval, stateMatches]
  | some pair =>
    rcases pair with ⟨name, kind⟩
    simp [matchesBody, Test.eval, stateMatches, Prod.ext_iff, eq_comm]

theorem union_meaning (left right : ReadEffect) :
    unionBody.eval {left, right} = unionReads left right := rfl

theorem callee_meaning (info : Metadata) (watch : WatchedObject) (callee : Nat) :
    calleeBody.eval {info, watch, callee} = calleeReads info watch callee := rfl

end Silver.ScalarReadEffects.Native
