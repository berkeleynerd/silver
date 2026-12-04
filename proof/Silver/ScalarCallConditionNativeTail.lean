module

public import Silver.ScalarCallConditionNativeResult
public import Silver.ScalarCallNativeInputMeaning
public import Silver.ScalarInitializerCellIntervals

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarReadEffects SourceBridge

/-- Immutable arguments of the recursive native condition functions. -/
structure Frame where
  text : Source
  context : ParseContext
  initials : ArrayBindings.InitializerCells.Storage
  catalog : Visibility.Catalog
  policy : NativeInput.Policy

abbrev Relation := Frame → Nat → ActiveFlow → Result
abbrev Tail := Frame → Result → ChainKind → Bool → ActiveFlow → Nat → Result

/-- The right operand is in scope only after the native Relation_Model call. -/
inductive FlowTerm : Bool → Type
  | incoming {ready} : FlowTerm ready
  | leftTrue {ready} : FlowTerm ready
  | leftFalse {ready} : FlowTerm ready
  | rightTrue : FlowTerm true
  | rightFalse : FlowTerm true
  | joined {ready} (left right : FlowTerm ready) : FlowTerm ready

def FlowTerm.render : FlowTerm ready → List String
  | .incoming => ["incoming"]
  | .leftTrue => ["result", ".", "when_true"]
  | .leftFalse => ["result", ".", "when_false"]
  | .rightTrue => ["right", ".", "when_true"]
  | .rightFalse => ["right", ".", "when_false"]
  | .joined a b => ["joined", "("] ++ a.render ++ [","] ++ b.render ++ [")"]

def FlowTerm.eval (incoming : ActiveFlow) (left : Result) : (term : FlowTerm ready) →
    (right : ready = true → Result) → ActiveFlow
  | .incoming, _ => incoming
  | .leftTrue, _ => left.value.whenTrue
  | .leftFalse, _ => left.value.whenFalse
  | .rightTrue, right => (right rfl).value.whenTrue
  | .rightFalse, right => (right rfl).value.whenFalse
  | .joined a b, right => (a.eval incoming left right).join (b.eval incoming left right)

structure Cases (α : Type) where
  shortAnd : α
  shortOr : α
  eager : α

def Cases.render (branches : Cases α) (render : α → List String) : List String :=
  expectedTokens "(if Selected = Short_And then" ++ render branches.shortAnd ++
    expectedTokens "elsif Selected = Short_Or then" ++ render branches.shortOr ++
    ["else"] ++ render branches.eager ++ [")"]

def Cases.select (branches : Cases α) : ChainKind → α
  | .shortAnd => branches.shortAnd
  | .shortOr => branches.shortOr
  | .eagerAnd | .eagerOr | .eagerXor => branches.eager

structure Aggregate where
  whenTrue : FlowTerm true
  whenFalse : FlowTerm true

def Aggregate.render (a : Aggregate) : List String :=
  expectedTokens "(Result.Count, Right.After," ++ a.whenTrue.render ++ [","] ++ a.whenFalse.render ++
    expectedTokens ", Model_Union_Reads (Catalog, Policy.Watch, Result.Reads, Right.Reads))"

def Aggregate.eval (a : Aggregate) (incoming : ActiveFlow) (left right : Result) : Result :=
  ⟨left.count, ⟨right.value.after, a.whenTrue.eval incoming left (fun _ => right),
    a.whenFalse.eval incoming left (fun _ => right)⟩, modelUnionBody.eval left.reads right.reads⟩

/-- Both grouped conjuncts are primaries of the source's outer disjunction.
The right check similarly groups its xor conjunct before disjunction. -/
inductive XorSpan | prefix | rhs

def XorSpan.render : XorSpan → List String
  | .prefix => expectedTokens "(Selected = Eager_Xor and then not Xor_Free (Text, Original_Start, Result.After))"
  | .rhs => expectedTokens "(Selected = Eager_Xor and then not Xor_Free (Text, After, Right.After))"

def XorSpan.eval (span : XorSpan) (text : Source) (op : ChainKind)
    (start leftAfter next rightAfter : Nat) : Bool :=
  op == .eagerXor && !(match span with
    | .prefix => xorFree text start leftAfter
    | .rhs => xorFree text next rightAfter)

structure TailBody where
  rightFlow : Cases (FlowTerm false)
  combined : Cases Aggregate

def tailBody : TailBody :=
  ⟨⟨.leftTrue, .leftFalse, .incoming⟩,
   ⟨⟨.rightTrue, .joined .leftFalse .rightFalse⟩, ⟨.joined .leftTrue .rightTrue, .rightFalse⟩, ⟨.incoming, .incoming⟩⟩⟩

def TailBody.render (b : TailBody) : List String :=
  expectedTokens "if Result.After = 0 then Invalid_Condition (Result.When_True) else" ++
    expectedTokens "(declare Selected : constant Chain_Kind := Chain_Token (Text, Result.After); begin" ++
    expectedTokens "(if Selected = No_Chain then Result elsif (Chained and then Operator /= Selected) or else" ++
    XorSpan.prefix.render ++ expectedTokens "then Invalid_Condition (Result.When_True) else" ++
    expectedTokens "(declare After : constant Literal_Position := Chain_After (Text, Result.After, Selected); begin" ++
    expectedTokens "(if After = 0 then Invalid_Condition (Result.When_True) else" ++
    expectedTokens "(declare Right : constant Condition_Result (Result.Count) := Relation_Model (Text, Context, After," ++
    b.rightFlow.render FlowTerm.render ++ expectedTokens ", Initials => Initials, Catalog => Catalog, Policy => Policy); begin" ++
    expectedTokens "(if Right.After = 0 or else" ++ XorSpan.rhs.render ++
    expectedTokens "then Invalid_Condition (Result.When_True) else Condition_Tail (Text, Context," ++
    b.combined.render Aggregate.render ++
    expectedTokens ", Selected, True, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start, Catalog => Catalog, Policy => Policy)))))))"

def TailBody.eval (b : TailBody) (relation : Relation) (tail : Tail) : Tail :=
  fun frame left operator chained incoming start =>
    let bad := invalid left.value.whenTrue
    if left.value.after = 0 then bad else
      match chainOperator frame.text left.value.after with
      | none => left
      | some selected =>
        if (chained && operator != selected) || XorSpan.prefix.eval frame.text selected start left.value.after 0 0 then bad else
          let next := chainAfter frame.text left.value.after selected
          if next = 0 then bad else
            let flow := (b.rightFlow.select selected).eval incoming left Bool.noConfusion
            let right := relation frame next flow
            if right.value.after = 0 || XorSpan.rhs.eval frame.text selected 0 0 next right.value.after then bad else
              tail frame ((b.combined.select selected).eval incoming left right) selected true incoming start

theorem tail_rightFlow (left : Result) (op : ChainKind) (incoming : ActiveFlow) :
    (tailBody.rightFlow.select op).eval incoming left Bool.noConfusion = chainContext left.value op incoming := by
  cases op <;> rfl

theorem tail_combined (ctx : ReadEffects.Context) (left right : ConditionReading) (count rightCount : Nat)
    (op : ChainKind) (incoming : ActiveFlow) :
    (tailBody.combined.select op).eval incoming (accepted ctx count left) (accepted ctx rightCount right) =
      accepted ctx count (left.join right op incoming) := by
  simp only [Aggregate.eval, accepted, model_union_reads, effects_join, ConditionReading.join_result]
  cases op <;> rfl

/-- Both rejections use the original Facts; the tail's internal rejected flow
does not escape this expression function. -/
inductive Exit | original | current

def Exit.render (name : String) : Exit → List String
  | .original => expectedTokens "Invalid_Condition (Facts)"
  | .current => [name]

def Exit.eval (facts : ActiveFlow) (current : Result) : Exit → Result
  | .original => invalid facts
  | .current => current

structure ConditionBody where
  firstRejected : Exit
  tailRejected : Exit
  tailAccepted : Exit

def conditionBody : ConditionBody := ⟨.original, .original, .current⟩

def ConditionBody.render (b : ConditionBody) : List String :=
  expectedTokens "declare Result : constant Condition_Result (Facts.Count) := Relation_Model (Text, Context, Position, Facts, Initials => Initials, Catalog => Catalog, Policy => Policy); begin (if Result.After = 0 then" ++
    b.firstRejected.render "result" ++
    expectedTokens "else (declare Final : constant Condition_Result (Facts.Count) := Condition_Tail (Text, Context, Result, Short_And, False, Initials => Initials, Incoming => Facts, Original_Start => Position, Catalog => Catalog, Policy => Policy); begin (if Final.After = 0 then" ++
    b.tailRejected.render "final" ++ ["else"] ++ b.tailAccepted.render "final" ++ [")", ")", ")"]

def ConditionBody.eval (b : ConditionBody) (relation : Relation) (tail : Tail) : Relation :=
  fun frame position facts =>
    let first := relation frame position facts
    if first.value.after = 0 then b.firstRejected.eval facts first else
      let final := tail frame first .shortAnd false facts position
      if final.value.after = 0 then b.tailRejected.eval facts final else b.tailAccepted.eval facts final

structure TailChecked (tokens : List String) : Prop extends UnionChecked tokens where
  tail : Source.expressionBody "condition_tail" tokens = some tailBody.render
  condition : Source.expressionBody "condition_model" tokens = some conditionBody.render

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative

