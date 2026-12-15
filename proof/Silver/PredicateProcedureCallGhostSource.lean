module

public import Silver.PredicateProcedureCallEquations
public import Silver.ComposeBooleanDeclarationSource
public import Silver.PredicateRawBody
public import Silver.SourceDeclarations

@[expose] public section

/-! The native Static identity helper compares every field of Body_Scan,
including dormant path bounds, both operation sets and the nested read effect. -/
namespace Silver.Predicate.ProcedureCallNative.BodyEquality
open Silver.SourceBridge

inductive Side | left | right

def Side.name : Side → String
  | .left => "left"
  | .right => "right"

def Side.cells (left right : StateCells) : Side → StateCells
  | .left => left
  | .right => right

structure StateComparison where
  lhs : Side
  rhs : Side

def StateComparison.render (test : StateComparison) : List String :=
  expectedTokens "for all Index in Packages.State_Index =>" ++
    [test.lhs.name, "(", "index", ")", "=", test.rhs.name, "(", "index", ")"]

def StateComparison.eval (test : StateComparison) (left right : StateCells) : Bool :=
  (List.finRange PackageBindings.maxStates).all fun i =>
    decide ((test.lhs.cells left right).get i = (test.rhs.cells left right).get i)

def stateComparison : StateComparison := ⟨.left, .right⟩

theorem stateComparison_meaning (left right : StateCells) :
    stateComparison.eval left right = decide (left = right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [StateComparison.eval, stateComparison, Side.cells, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro bits
    apply Vector.ext
    intro i bound
    exact of_decide_eq_true (bits ⟨i, bound⟩ (List.mem_finRange _))
  · rintro rfl i _
    simp

def sameRoutineCells (left right : RoutineCells) : Bool :=
  (List.finRange PackageBindings.maxRoutines).all fun i =>
    decide (left.get i = right.get i)

theorem sameRoutineCells_meaning (left right : RoutineCells) :
    sameRoutineCells left right = decide (left = right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameRoutineCells, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro bits
    apply Vector.ext
    intro i bound
    exact bits ⟨i, bound⟩ (List.mem_finRange _)
  · rintro rfl i _
    simp

structure RawReadEffect where
  stateReads : StateCells
  watchedObject : Bool
  queriesValidity : Bool
  directCallees : RoutineCells
  deriving DecidableEq

def RawBody.readEffect (body : RawBody) : RawReadEffect :=
  ⟨body.reads, body.watchedObject, body.queriesValidity, body.directCallees⟩

def stateSetCall (path : List String) : List String :=
  ["same_state_set", "(", "left", "."] ++ path ++ [",", "right", "."] ++ path ++ [")"]

inductive ReadClause | watchedObject | queriesValidity | directCallees | stateReads

def ReadClause.render : ReadClause → List String
  | .watchedObject => expectedTokens "Left.Watched_Object = Right.Watched_Object"
  | .queriesValidity => expectedTokens "Left.Queries_Validity = Right.Queries_Validity"
  | .directCallees => expectedTokens
      "(for all I in Packages.Routine_Index => Left.Direct_Callees (I) = Right.Direct_Callees (I))"
  | .stateReads => stateSetCall ["state_reads"]

def ReadClause.eval (left right : RawReadEffect) : ReadClause → Bool
  | .watchedObject => decide (left.watchedObject = right.watchedObject)
  | .queriesValidity => decide (left.queriesValidity = right.queriesValidity)
  | .directCallees => sameRoutineCells left.directCallees right.directCallees
  | .stateReads => stateComparison.eval left.stateReads right.stateReads

def readClauses : List ReadClause := [.watchedObject, .queriesValidity, .directCallees, .stateReads]
def readRendered : List String := (readClauses.map ReadClause.render |>.intersperse ["and", "then"]).flatten
def sameReadEffect (left right : RawReadEffect) : Bool := readClauses.all (ReadClause.eval left right)

theorem sameReadEffect_meaning (left right : RawReadEffect) :
    sameReadEffect left right = decide (left = right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameReadEffect, readClauses, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, ReadClause.eval, sameRoutineCells_meaning, stateComparison_meaning, decide_eq_true_eq]
  constructor
  · rintro ⟨watched, validity, callees, states⟩
    cases left
    cases right
    simp_all
  · rintro rfl
    simp

inductive Clause
  | count | facts | position | target | capacity | assigned | output
  | directUses | calledUses | outputOnInvalid | reads | writes
  deriving DecidableEq

def Clause.render : Clause → List String
  | .facts => expectedTokens "Same_Flow (Left.Facts, Right.Facts)"
  | .count => expectedTokens "Left.Count = Right.Count"
  | .position => expectedTokens "Left.Position = Right.Position"
  | .target => expectedTokens "Left.Target = Right.Target"
  | .capacity => expectedTokens "Left.Capacity = Right.Capacity"
  | .assigned => expectedTokens "Left.Assigned = Right.Assigned"
  | .output => expectedTokens "Left.Output = Right.Output"
  | .directUses => expectedTokens "Left.Direct_Uses = Right.Direct_Uses"
  | .calledUses => expectedTokens "Left.Called_Uses = Right.Called_Uses"
  | .outputOnInvalid => expectedTokens "Left.Output_On_Invalid = Right.Output_On_Invalid"
  | .reads => expectedTokens "Same_Read_Effect (Left.Reads, Right.Reads)"
  | .writes => stateSetCall ["writes"]

/-- Same_Flow is the existing native Logical_Equal callee, whose complete
contracts and implementation remain independently verified. Its raw storage
retains all five native path fields and every native 1 .. Count cell. -/
def Clause.eval (sameFlow : RawFlow → RawFlow → Bool)
    (left right : RawBody) : Clause → Bool
  | .count => decide (left.count = right.count)
  | .facts => sameFlow left.facts right.facts
  | .position => decide (left.position = right.position)
  | .target => decide (left.target = right.target)
  | .capacity => decide (left.capacity = right.capacity)
  | .assigned => decide (left.assigned = right.assigned)
  | .output => decide (left.output = right.output)
  | .directUses => decide (left.directUses = right.directUses)
  | .calledUses => decide (left.calledUses = right.calledUses)
  | .outputOnInvalid => decide (left.outputOnInvalid = right.outputOnInvalid)
  | .reads => sameReadEffect left.readEffect right.readEffect
  | .writes => stateComparison.eval left.writes right.writes

def clauses : List Clause :=
  [.count, .facts, .position, .target, .capacity, .assigned, .output,
   .directUses, .calledUses, .outputOnInvalid, .reads, .writes]
def rendered : List String := (clauses.map Clause.render |>.intersperse ["and", "then"]).flatten
def eval (sameFlow : RawFlow → RawFlow → Bool) (left right : RawBody) : Bool :=
  clauses.all (Clause.eval sameFlow left right)

/-- Count, complete path record and the complete constrained vector. Native
vector bounds are fixed to 1 .. Count; list equality therefore covers every
native cell, including the empty vector, without inventing inactive values. -/
def modelSameFlow (left right : RawFlow) : Bool :=
  decide (left.count = right.count) && decide (left.path = right.path) &&
    decide (left.values = right.values)

theorem modelSameFlow_meaning (left right : RawFlow) :
    modelSameFlow left right = decide (left = right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [modelSameFlow, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, path⟩, values⟩
    cases left
    cases right
    simp_all
  · intro equal
    subst right
    simp

/-- No Valid_Body or nonempty-count restriction: all fields of arbitrary native
record interpretations participate, including invalid positions and Count = 0. -/
theorem meaning (sameFlow : RawFlow → RawFlow → Bool)
    (flowMeaning : ∀ left right, sameFlow left right = decide (left = right))
    (left right : RawBody) : eval sameFlow left right = decide (left = right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval, clauses, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Clause.eval, flowMeaning, sameReadEffect_meaning, stateComparison_meaning, decide_eq_true_eq]
  constructor
  · rintro ⟨_, facts, position, target, capacity, assigned, output, direct, called, risk, reads, writes⟩
    cases left
    cases right
    simp_all [RawBody.readEffect]
  · intro equal
    subst right
    simp

/-- Full native helper contract, under exactly its raw equality precondition. -/
theorem contract (sameFlow : RawFlow → RawFlow → Bool)
    (flowMeaning : ∀ left right, sameFlow left right = decide (left = right))
    (left right : RawBody) (equal : left = right) :
    eval sameFlow left right = true ∧ left = right := by
  rw [meaning sameFlow flowMeaning]
  exact ⟨by simp [equal], equal⟩

theorem model_contract (left right : RawBody) (equal : left = right) :
    eval modelSameFlow left right = true ∧ left = right :=
  contract modelSameFlow modelSameFlow_meaning left right equal

/-- Equality projects forward. The converse is deliberately absent because
unreachable native Lower/Upper fields are erased by the path projection. -/
theorem projection_preserved (left right : RawBody)
    (same : eval modelSameFlow left right = true) : left.project = right.project := by
  rw [meaning modelSameFlow modelSameFlow_meaning] at same
  exact congrArg RawBody.project (of_decide_eq_true same)

theorem application_preserved (left right : RawBody) (allowProcedureCalls : Bool)
    (same : eval modelSameFlow left right = true) :
    left.application allowProcedureCalls = right.application allowProcedureCalls := by
  rw [meaning modelSameFlow modelSameFlow_meaning] at same
  exact congrArg (fun body : RawBody => body.application allowProcedureCalls) (of_decide_eq_true same)

/-- Regression for the exact noninjective path projection: both native Count=0
records project identically, but their dormant native bounds remain unequal. -/
theorem dormant_bounds_distinguished (reads writes : StateCells) (watchedObject queriesValidity : Bool)
    (directCallees : RoutineCells) (directUses calledUses : Names.OperationSet) (outputOnInvalid : Bool) :
    let left : RawBody :=
      { position := 0, target := 0, capacity := 0, facts := ⟨⟨0, 0, false, false, true⟩, []⟩,
        assigned := false, output := false, reads, writes, watchedObject, queriesValidity,
        directCallees, directUses, calledUses, outputOnInvalid }
    let right := {left with facts := ⟨⟨1, 1, false, false, true⟩, []⟩}
    left.project = right.project ∧ eval modelSameFlow left right = false := ⟨rfl, rfl⟩

/-- The native vector has exactly 1 .. Count cells. This storage view retains
arbitrary functions only to enumerate those cells; no outside cell is native. -/
structure RawStorage where
  count : Nat
  path : PathFacts.Native.Context
  values : Nat → Integer.Interval

def RawStorage.active (storage : RawStorage) : RawFlow :=
  ⟨storage.path, List.ofFn fun index : Fin storage.count => storage.values (index.val + 1)⟩

theorem RawStorage.active_count (storage : RawStorage) : storage.active.count = storage.count := by
  simp [RawStorage.active, RawFlow.count]

theorem RawStorage.active_ext (left right : RawStorage) (size : left.count = right.count)
    (path : left.path = right.path)
    (cells : ∀ index, 1 ≤ index → index ≤ left.count → left.values index = right.values index) :
    left.active = right.active := by
  cases left with
  | mk leftCount leftPath leftValues =>
    cases right with
    | mk rightCount rightPath rightValues =>
      dsimp only at size path cells
      subst rightCount
      subst rightPath
      unfold RawStorage.active
      congr 1
      apply congrArg List.ofFn
      funext index
      exact cells (index.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt index.isLt)

/-- Native Body_Scan constrains Facts by its Count discriminant, and Facts.Values
has exactly 1 .. Count bounds. The list representation includes every such cell;
the count is derived from this store, not assumed positive or independently lost. -/
def fromStorage (facts : RawStorage) (position target capacity : Nat)
    (assigned output : Bool) (reads : RawReadEffect) (writes : StateCells)
    (directUses calledUses : Names.OperationSet) (outputOnInvalid : Bool) : RawBody :=
  { position, target, capacity, facts := facts.active, assigned, output,
    reads := reads.stateReads, writes, watchedObject := reads.watchedObject,
    queriesValidity := reads.queriesValidity, directCallees := reads.directCallees,
    directUses, calledUses, outputOnInvalid }

theorem fromStorage_count (facts : RawStorage) (position target capacity : Nat)
    (assigned output : Bool) (reads : RawReadEffect) (writes : StateCells)
    (directUses calledUses : Names.OperationSet) (outputOnInvalid : Bool) :
    (fromStorage facts position target capacity assigned output reads writes directUses calledUses outputOnInvalid).count =
      facts.count :=
  facts.active_count

theorem fromStorage_ext (left right : RawStorage) (size : left.count = right.count)
    (path : left.path = right.path)
    (cells : ∀ index, 1 ≤ index → index ≤ left.count → left.values index = right.values index)
    (position target capacity : Nat) (assigned output : Bool) (reads : RawReadEffect) (writes : StateCells)
    (directUses calledUses : Names.OperationSet) (outputOnInvalid : Bool) :
    fromStorage left position target capacity assigned output reads writes directUses calledUses outputOnInvalid =
      fromStorage right position target capacity assigned output reads writes directUses calledUses outputOnInvalid := by
  unfold fromStorage
  rw [RawStorage.active_ext left right size path cells]

/-- This node names only Lemma_Body_Equality; it is not a generic ignored call. -/
structure StaticCall where
  left : Expr .scan
  right : Expr .scan

def StaticCall.render (call : StaticCall) : List String :=
  ["lemma_body_equality", "("] ++ call.left.render ++ [","] ++ call.right.render ++ [")", ";"]
def StaticCall.wellFormed (call : StaticCall) : Bool :=
  call.left.value && call.right.value && call.left.wellFormed && call.right.wellFormed
def StaticCall.scoped (call : StaticCall) (scope : Scope) : Bool :=
  call.left.scoped scope && call.right.scoped scope
def StaticCall.eval (_call : StaticCall) (calls : Calls) (locals : Locals)
    (continuation : Command ty) : ty.meaning := continuation.eval calls locals

theorem static_call_erased (call : StaticCall) (calls : Calls) (locals : Locals)
    (continuation : Command ty) :
    call.eval calls locals continuation = continuation.eval calls locals := rfl

def updatesCall : StaticCall :=
  let text : Expr .source := .variable "text"
  let context : Expr .context := .variable "context"
  let scan : Expr .scan := .variable "scan"
  let catalog : Expr .metadata := .variable "catalog"
  let last : Expr .number := .variable "last"
  let callFirst : Expr .number := .variable "call_first"
  let callAfter : Expr .number := .variable "call_after"
  ⟨apply9 (.function .updatesModel) text context (.field .scanFacts scan) scan catalog
      (.variable "first") last callFirst callAfter,
   apply12 (.function .updatesTail) text context (.field .scanFacts scan) (.variable "current") catalog
      (.variable "first") last (.variable "index") (.variable "named") (.variable "seen") callFirst callAfter⟩

def updatesScope : Scope :=
  [(.source, "text"), (.context, "context"), (.scan, "scan"), (.scan, "current"),
   (.metadata, "catalog"), (.number, "first"), (.number, "index"), (.number, "last"),
   (.number, "call_first"), (.number, "call_after"), (.truth, "named"), (.formalSet, "seen")]

theorem updates_call_checked :
    updatesCall.wellFormed = true ∧ updatesCall.scoped updatesScope = true ∧
    (StaticCall.mk (.beginValue updatesCall.left) updatesCall.right).wellFormed = false ∧
    updatesCall.scoped (updatesScope.filter (fun entry => entry.2 != "scan")) = false ∧
    updatesCall.scoped (updatesScope.filter (fun entry => entry.2 != "current")) = false := by
  decide +kernel

def sameBodyHeader : List String := expectedTokens "(Left, Right : Body_Scan) return Boolean"
def sameBodyAspects : List String := expectedTokens
  "with Ghost => Static, Global => null, Annotate => (GNATprove, Logical_Equal)"
def lemmaHeader : List String := expectedTokens
  "(Left, Right : Body_Scan) with Ghost => Static, Global => null, Pre => Left = Right, Post => Same_Body (Left, Right) and then Left = Right"

inductive LemmaStep | flow | equalReads | readStates | sameReads | sameWrites

def LemmaStep.render : LemmaStep → List String
  | .flow => expectedTokens "Lemma_Flow_Equality (Left.Facts, Right.Facts);"
  | .equalReads => expectedTokens "pragma Assert (Static => Left.Reads = Right.Reads);"
  | .readStates => expectedTokens "pragma Assert (Static =>" ++ stateSetCall ["reads", ".", "state_reads"] ++ [")", ";"]
  | .sameReads => expectedTokens "pragma Assert (Static =>" ++ Clause.reads.render ++ [")", ";"]
  | .sameWrites => expectedTokens "pragma Assert (Static =>" ++ Clause.writes.render ++ [")", ";"]

def LemmaStep.obligation (left right : RawBody) : LemmaStep → Prop
  | .flow => left.facts = right.facts ∧ modelSameFlow left.facts right.facts = true
  | .equalReads => left.readEffect = right.readEffect
  | .readStates => stateComparison.eval left.readEffect.stateReads right.readEffect.stateReads = true
  | .sameReads => Clause.reads.eval modelSameFlow left right = true
  | .sameWrites => Clause.writes.eval modelSameFlow left right = true

def lemmaSteps : List LemmaStep := [.flow, .equalReads, .readStates, .sameReads, .sameWrites]
def lemmaBody : List String :=
  ["begin"] ++ lemmaSteps.flatMap LemmaStep.render ++ ["end", "lemma_body_equality", ";"]

theorem lemma_contract (left right : RawBody) (equal : left = right) :
    (∀ step ∈ lemmaSteps, step.obligation left right) ∧ eval modelSameFlow left right = true ∧ left = right := by
  refine ⟨?_, model_contract left right equal⟩
  subst right
  intro step _
  cases step <;> simp [LemmaStep.obligation, Clause.eval, modelSameFlow_meaning,
    sameReadEffect_meaning, stateComparison_meaning]

/-- Retain the complete named procedure body; no token or assertion is erased
by extraction. Only the checked Ghost aspect authorizes runtime erasure. -/
def ordinaryBodies : List String → List (List String)
  | [] => []
  | "procedure" :: name :: tokens =>
      let later := ordinaryBodies (name :: tokens)
      if name == "lemma_body_equality" then
        match headerEnd 0 tokens with
        | some (header, "is") =>
            match Compose.BooleanDeclarationNative.SourceChecks.throughEnd name
                (tokens.drop (header.length + 1)) with
            | some body => body :: later
            | none => later
        | _ => later
      else later
  | _ :: tokens => ordinaryBodies tokens

def ordinaryBody (tokens : List String) : Option (List String) :=
  match ordinaryBodies tokens with | [body] => some body | _ => none

structure Checked (tokens : List String) : Prop where
  stateHeader : functionHeader "same_state_set" "is" tokens =
    some (expectedTokens "(Left, Right : Packages.State_Set) return Boolean")
  stateBody : expressionDeclaration "same_state_set" tokens = some (stateComparison.render, sameBodyAspects)
  readHeader : functionHeader "same_read_effect" "is" tokens =
    some (expectedTokens "(Left, Right : Scalar_Expressions.Read_Effect) return Boolean")
  readBody : expressionDeclaration "same_read_effect" tokens = some (readRendered, sameBodyAspects)
  sameHeader : functionHeader "same_body" "is" tokens = some sameBodyHeader
  sameBody : expressionDeclaration "same_body" tokens = some (rendered, sameBodyAspects)
  lemmaHeader : procedureHeader "lemma_body_equality" "is" tokens = some lemmaHeader
  lemmaBody : ordinaryBody tokens = some lemmaBody

namespace Application

structure Raw where
  scan : RawBody
  allowProcedureCalls : Bool := true
  acquiresProtected : Bool := false

def Raw.project (value : Raw) : ApplicationPackages.ApplicationScan :=
  {value.scan.application value.allowProcedureCalls with acquiresProtected := value.acquiresProtected}

inductive BodyOperand | input | component | invalid (arg : BodyOperand)

def BodyOperand.render : BodyOperand → List String
  | .input => ["scan"]
  | .component => ["value", ".", "scan"]
  | .invalid arg => ["invalid_body", "("] ++ arg.render ++ [")"]

def BodyOperand.eval (invalidBodyCall : RawBody → RawBody) (scan : RawBody) (value : Raw) : BodyOperand → RawBody
  | .input => scan
  | .component => value.scan
  | .invalid arg => invalidBodyCall (arg.eval invalidBodyCall scan value)

inductive Construction | aggregate (arg : BodyOperand) | update (arg : BodyOperand)

def Construction.render : Construction → List String
  | .aggregate arg =>
      ["count", "=>"] ++ arg.render ++ [".", "count", ",", "scan", "=>"] ++ arg.render ++
        [",", "others", "=>", "<", ">"]
  | .update arg => ["value", "with", "delta", "scan", "=>"] ++ arg.render

def Construction.eval (invalidBodyCall : RawBody → RawBody) (scan : RawBody) (value : Raw) : Construction → Raw
  | .aggregate arg => ⟨arg.eval invalidBodyCall scan value, true, false⟩
  | .update arg => {value with scan := arg.eval invalidBodyCall scan value}

def lift : Construction := .aggregate .input
def fail : Construction := .update (.invalid .component)

/-- The aggregate retains the original raw body, including dormant path bounds.
The delta aggregate preserves the incoming permission and acquisition flag. -/
theorem raw_constructions (scan : RawBody) (value : Raw) :
    lift.eval RawBody.invalid scan value = ⟨scan, true, false⟩ ∧
    fail.eval RawBody.invalid scan value = {value with scan := value.scan.invalid} :=
  ⟨rfl, rfl⟩

/-- Projection retains the complete raw read effect and both state masks.
The aggregate uses Ada's enclosing permission and acquisition defaults;
invalidation preserves both incoming enclosing flags. -/
theorem projected (scan : RawBody) (value : Raw) :
    (lift.eval RawBody.invalid scan value).project =
      { scan := scan.project, allowProcedureCalls := true,
        reads := scan.reads.toList, writes := scan.writes.toList,
        watchedObject := scan.watchedObject, queriesValidity := scan.queriesValidity,
        directCallees := scan.directCallees.toList, acquiresProtected := false } ∧
    (lift.eval RawBody.invalid scan value).project.count = scan.count ∧
    (fail.eval RawBody.invalid scan value).project = ApplicationPackages.invalidApplication value.project :=
  ⟨rfl, rfl, rfl⟩

structure Checked (tokens : List String) : Prop where
  declaration : Lexical.SourceBridge.discriminatedRecordDeclaration "application_scan" tokens = some (expectedTokens
    "(Count : Scalar_Expressions.Binding_Count) is record Scan : Body_Scan (Count); Allow_Procedure_Calls : Boolean := True; Acquires_Protected : Boolean := False; end record")
  liftHeader : functionHeader "application_of" "is" tokens = some (expectedTokens
    "(Scan : Body_Scan) return Application_Scan")
  liftBody : expressionDeclaration "application_of" tokens = some (lift.render, [])
  failHeader : functionHeader "invalid_application" "is" tokens = some (expectedTokens
    "(Value : Application_Scan) return Application_Scan")
  failBody : expressionDeclaration "invalid_application" tokens = some (fail.render, [])

end Application

end Silver.Predicate.ProcedureCallNative.BodyEquality
