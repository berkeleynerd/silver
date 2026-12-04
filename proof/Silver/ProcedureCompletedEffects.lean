module

public import Silver.ApplicationPackageTypes
public import Silver.ProcedureEffectSummary
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ProcedureEffects.CompletedSource
open ApplicationPackages SourceBridge Names

inductive Uses
  | directField | calledField | localDirect
  | addQuery (uses : Uses)
  | union (left right : Uses)

def Uses.eval (scan : ApplicationScan) (direct : OperationSet) : Uses → OperationSet
  | .directField => scan.scan.directUses
  | .calledField => scan.scan.calledUses
  | .localDirect => direct
  | .addQuery uses => (uses.eval scan direct).withValidityQuery scan.queriesValidity
  | .union left right => (left.eval scan direct).union (right.eval scan direct)

def Uses.render : Uses → List String
  | .directField => expectedTokens "Scan.Direct_Uses"
  | .calledField => expectedTokens "Scan.Called_Uses"
  | .localDirect => ["direct"]
  | .addQuery uses => expectedTokens "Names.With_Validity_Query (" ++ uses.render ++
      expectedTokens ", Scan.Reads.Queries_Validity)"
  | .union left right => expectedTokens "Names.Union (" ++ left.render ++ [","] ++ right.render ++ [")"]

/-- Scan is the function parameter; Direct enters scope only after its
initializer. Visit every operand, including nested helper calls. -/
def Uses.scoped (hasDirect : Bool) : Uses → Bool
  | .directField | .calledField => true
  | .localDirect => hasDirect
  | .addQuery uses => uses.scoped hasDirect
  | .union left right => left.scoped hasDirect && right.scoped hasDirect

inductive Flag | possibleOutput | completed

def Flag.eval (scan : ApplicationScan) : Flag → Bool
  | .possibleOutput => scan.scan.outputOnInvalid
  | .completed => Predicate.completed scan.scan.facts.path

def Flag.render : Flag → List String
  | .possibleOutput => expectedTokens "Scan.Output_On_Invalid"
  | .completed => expectedTokens "Paths.Completed (Scan.Facts.Path)"

/-- The declare expression binds the selection of the owning procedure. The
same bound value supplies the direct field and an operand of the union. -/
structure Body where
  binding : Uses
  direct : Uses
  transitive : Uses
  hazard : Flag
  rejection : Flag

def Body.eval (b : Body) (scan : ApplicationScan) : ProcedureBindings.EffectSummary :=
  let direct := b.binding.eval scan {}
  ⟨b.direct.eval scan direct, b.transitive.eval scan direct, b.hazard.eval scan, b.rejection.eval scan⟩

def Body.render (b : Body) : List String :=
  expectedTokens "declare Direct : constant Names.Operation_Set :=" ++ b.binding.render ++
    expectedTokens "; begin (Direct_Uses =>" ++ b.direct.render ++
    expectedTokens ", Transitive_Uses =>" ++ b.transitive.render ++
    expectedTokens ", Output_On_Invalid =>" ++ b.hazard.render ++
    expectedTokens ", Rejects_Invalid =>" ++ b.rejection.render ++ [")"]

def Body.scoped (b : Body) : Bool :=
  b.binding.scoped false && b.direct.scoped true && b.transitive.scoped true

def implementation : Body :=
  ⟨.addQuery .directField, .localDirect, .union .localDirect .calledField, .possibleOutput, .completed⟩

theorem binding_scope_controls :
    implementation.scoped = true ∧
    ({implementation with binding := .localDirect} : Body).scoped = false ∧
    ({implementation with binding := .addQuery (.union .directField .localDirect)} : Body).scoped = false ∧
    ({implementation with transitive := .union .localDirect (.addQuery .calledField)} : Body).scoped = true := by
  decide +kernel

theorem meaning (scan : ApplicationScan) : implementation.eval scan = scan.completedEffects := rfl

theorem completed_summary (scan : ApplicationScan) :
    ofMetadata scan.completedEffects = Summary.ofExit scan.scan.outputOnInvalid scan.scan.facts.path := rfl

theorem postcondition (scan : ApplicationScan) (op : Operation) :
    (implementation.eval scan).outputOnInvalid = scan.scan.outputOnInvalid ∧
    (implementation.eval scan).rejectsInvalid = Predicate.completed scan.scan.facts.path ∧
    (implementation.eval scan).directUses.get op =
      (scan.scan.directUses.get op || (decide (op = .validity) && scan.queriesValidity)) ∧
    (implementation.eval scan).transitiveUses.get op =
      ((implementation.eval scan).directUses.get op || scan.scan.calledUses.get op) := by
  refine ⟨rfl, rfl, ?_, OperationSet.get_union ..⟩
  change (scan.scan.directUses.withValidityQuery scan.queriesValidity).get op = _
  rw [OperationSet.withValidityQuery, OperationSet.get_set]
  by_cases same : op = .validity
  · subst op
    simp [OperationSet.get]
  · simp [same]

def signature := expectedTokens "(Scan : Body_Scan) return Procedures.Effect_Summary"

def contract := expectedTokens
  "with Global => null, Post => (Static => Completed_Effects'Result.Output_On_Invalid = Scan.Output_On_Invalid and then Completed_Effects'Result.Rejects_Invalid = Paths.Completed (Scan.Facts.Path) and then (for all Op in Names.Operation_Kind => Completed_Effects'Result.Direct_Uses (Op) = (Scan.Direct_Uses (Op) or (Op = Names.Validity_Call and Scan.Reads.Queries_Validity)) and then Completed_Effects'Result.Transitive_Uses (Op) = (Completed_Effects'Result.Direct_Uses (Op) or Scan.Called_Uses (Op))))"

def Checked (tokens : List String) : Prop :=
  implementation.scoped = true ∧
    functionHeader "completed_effects" "is" tokens = some signature ∧
    expressionDeclaration "completed_effects" tokens = some (implementation.render, contract)

end Silver.ProcedureEffects.CompletedSource
