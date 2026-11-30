module

public import Silver.ScalarCallReadEffectFootprints

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.ReadEffects.Locality
open Packages Initializers

/-- Package expression bodies have scalar formals and no local declaration
region. These shape facts must be derived from their actual closed header and
reader. They are not inferred from generic occurrence-table well-formedness. -/
def characterScalar : Character.Expr → Prop
  | .literal _ | .reference _ => True
  | .indexed _ _ index => scalarExpression index = true
  | .parenthesized term => characterScalar term

def stringScalar : Bindings.Value → Prop
  | .literal _ | .reference _ | .argument => True
  | .image term => scalarExpression term = true
  | .slice _ _ a b => scalarExpression a = true ∧ scalarExpression b = true
  | .character term => characterScalar term
  | .replace _ _ index replacement => scalarExpression index = true ∧ characterScalar replacement

def conditionScalar : Predicate.Condition → Prop
  | .inputValid | .booleanLiteral _ | .booleanName _ | .lengthCompare _ _ _ => True
  | .booleanArrayRead _ _ => False
  | .stringCompare _ a b => (∀ atom ∈ a, stringScalar atom) ∧ (∀ atom ∈ b, stringScalar atom)
  | .scalarCompare _ a b => scalarExpression a = true ∧ scalarExpression b = true
  | .characterCompare _ a b => characterScalar a ∧ characterScalar b
  | .parenthesized term | .negated term => conditionScalar term
  | .andThen a b | .orElse a b | .eager _ a b | .booleanCompare _ a b => conditionScalar a ∧ conditionScalar b

def integerScalar : IntegerOperand → Prop
  | .existing term => scalarExpression term = true
  | .call _ => True
  | .indexed _ _ => False
  | .unary _ term => integerScalar term
  | .binary _ a b => integerScalar a ∧ integerScalar b

def textScalar : TextTerm → Prop
  | .literal _ | .reference _ | .argument => True
  | .image value | .characterAt _ value => integerScalar value
  | .slice _ a b => integerScalar a ∧ integerScalar b
  | .concatenate a b => textScalar a ∧ textScalar b

def booleanScalar : BooleanOperand → Prop
  | .existing term => conditionScalar term
  | .call _ => True
  | .scalarCompare _ a b => integerScalar a ∧ integerScalar b
  | .textCompare relation => textScalar relation.left ∧ textScalar relation.right
  | .indexed _ _ => False
  | .grouped term | .negated term => booleanScalar term
  | .shortCircuit _ a b | .eager _ a b => booleanScalar a ∧ booleanScalar b

def actualScalar : ExpressionActual → Prop
  | .integer term => integerScalar term
  | .boolean term => booleanScalar term
  | .array _ _ => False

/-- Preserve all non-scalar invocation inputs while viewing the actual shared
scalar state through the original declaration layout. -/
def state (base : State) (layout : FrameLayout) (shared : SharedState) : State :=
  {base with integers := (shared.view layout).integers, booleans := (shared.view layout).booleans}

def Included (small big : List ScalarProcedures.Cell) : Prop := ∀ cell ∈ small, cell ∈ big

theorem Included.left {a b cells : List ScalarProcedures.Cell} (h : Included (a ++ b) cells) : Included a cells :=
  fun cell member => h cell (List.mem_append_left _ member)

theorem Included.right {a b cells : List ScalarProcedures.Cell} (h : Included (a ++ b) cells) : Included b cells :=
  fun cell member => h cell (List.mem_append_right _ member)

theorem Included.collect {f : α → List ScalarProcedures.Cell} {items : List α} {cells}
    (h : Included (Footprint.collect (items.map f)) cells) {item} (member : item ∈ items) : Included (f item) cells := by
  intro cell inside
  exact h cell (List.mem_flatten.mpr ⟨f item, List.mem_map.mpr ⟨item, member, rfl⟩, inside⟩)

section Evaluation
variable {cells : List ScalarProcedures.Cell} {first second : SharedState}
  (same : SharedAgreement cells first second) (base : State) (layout : FrameLayout)
  (callees : Callee → List ScalarProcedures.Cell)
include same

private theorem scalar_same (slot : Nat) (covered : Included (Footprint.scalarCells layout slot) cells) :
    (state base layout second).integers slot = (state base layout first).integers slot := by
  cases placed : layout.integers slot with
  | global identity =>
      have read := same.globals (.integer identity) (covered _ (by simp [Footprint.scalarCells, placed]))
      simpa only [state, SharedState.view, SharedState.integer, placed] using Value.integer.inj read
  | «local» identity => simp [state, SharedState.view, SharedState.integer, placed, same.locals]

private theorem boolean_same (slot : Nat) (covered : Included (Footprint.booleanCells layout slot) cells) :
    (state base layout second).booleans slot = (state base layout first).booleans slot := by
  cases placed : layout.booleans slot with
  | global identity =>
      have read := same.globals (.boolean identity) (covered _ (by simp [Footprint.booleanCells, placed]))
      simpa only [state, SharedState.view, SharedState.boolean, placed] using Value.boolean.inj read
  | «local» identity => simp [state, SharedState.view, SharedState.boolean, placed, same.locals]

theorem integerExisting_agrees (term : Integer.Expr) (shape : scalarExpression term = true)
    (covered : Included (Footprint.integerExisting layout callees term) cells) :
    term.checkedEvaluate (state base layout second).integers =
      term.checkedEvaluate (state base layout first).integers := by
  induction term with
  | literal | snapshot => rfl
  | name slot => exact congrArg Integer.checkedValue (scalar_same same base layout slot covered)
  | indexed => simp [scalarExpression, frameExpression] at shape
  | positive _ ih | negative _ ih | absolute _ ih | parenthesized _ ih =>
      simp only [Integer.Expr.checkedEvaluate, ih shape covered]
  | add _ _ ihl ihr | subtract _ _ ihl ihr | multiply _ _ ihl ihr | divide _ _ ihl ihr | modulo _ _ ihl ihr | remainder _ _ ihl ihr =>
      obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp shape
      simp only [Integer.Expr.checkedEvaluate, ihl l covered.left, ihr r covered.right]

theorem characterExisting_agrees (term : Character.Expr) (shape : characterScalar term)
    (covered : Included (Footprint.characterExisting layout callees term) cells) :
    term.checkedEvaluate base.values (state base layout second).integers =
      term.checkedEvaluate base.values (state base layout first).integers := by
  induction term with
  | literal | reference => rfl
  | indexed target lower index =>
      simp only [Character.Expr.checkedEvaluate, integerExisting_agrees same base layout callees index shape covered]
  | parenthesized _ ih => exact ih shape covered

theorem stringExisting_agrees (term : Bindings.Value) (shape : stringScalar term)
    (covered : Included (Footprint.stringExisting layout callees term) cells) :
    Compose.Operand.checkedEvaluate base.values base.input term (state base layout second).integers =
      Compose.Operand.checkedEvaluate base.values base.input term (state base layout first).integers := by
  cases term with
  | literal | reference | argument => rfl
  | image value =>
      simp only [Compose.Operand.checkedEvaluate, integerExisting_agrees same base layout callees value shape covered]
  | slice target lower a b =>
      simp only [Compose.Operand.checkedEvaluate,
        integerExisting_agrees same base layout callees a shape.1 covered.left,
        integerExisting_agrees same base layout callees b shape.2 covered.right]
  | character value =>
      simp only [Compose.Operand.checkedEvaluate, characterExisting_agrees same base layout callees value shape covered]
  | replace target lower index replacement =>
      simp only [Compose.Operand.checkedEvaluate,
        integerExisting_agrees same base layout callees index shape.1 covered.left,
        characterExisting_agrees same base layout callees replacement shape.2 covered.right]

theorem strings_agree (terms : List Bindings.Value) (shape : ∀ term ∈ terms, stringScalar term)
    (covered : Included (Footprint.collect (terms.map (Footprint.stringExisting layout callees))) cells) :
    Compose.Expression.checkedEvaluate base.values base.input terms (state base layout second).integers =
      Compose.Expression.checkedEvaluate base.values base.input terms (state base layout first).integers := by
  induction terms with
  | nil => rfl
  | cons head tail ih =>
      simp only [Compose.Expression.checkedEvaluate,
        stringExisting_agrees same base layout callees head (shape head List.mem_cons_self) covered.left,
        ih (fun t m => shape t (List.mem_cons_of_mem _ m)) covered.right]

theorem conditionExisting_agrees (term : Predicate.Condition) (shape : conditionScalar term)
    (covered : Included (Footprint.conditionExisting layout callees term) cells) :
    term.checkedEvaluate base.values base.input base.inputValid (state base layout second).integers (state base layout second).booleans =
      term.checkedEvaluate base.values base.input base.inputValid (state base layout first).integers (state base layout first).booleans := by
  induction term with
  | inputValid | booleanLiteral | lengthCompare => rfl
  | booleanArrayRead => contradiction
  | booleanName slot => exact congrArg some (boolean_same same base layout slot covered)
  | stringCompare _ a b =>
      simp only [Predicate.Condition.checkedEvaluate,
        strings_agree same base layout callees a shape.1 covered.left,
        strings_agree same base layout callees b shape.2 covered.right]
  | scalarCompare _ a b =>
      simp only [Predicate.Condition.checkedEvaluate,
        integerExisting_agrees same base layout callees a shape.1 covered.left,
        integerExisting_agrees same base layout callees b shape.2 covered.right]
  | characterCompare _ a b =>
      simp only [Predicate.Condition.checkedEvaluate,
        characterExisting_agrees same base layout callees a shape.1 covered.left,
        characterExisting_agrees same base layout callees b shape.2 covered.right]
  | parenthesized _ ih | negated _ ih =>
      simp only [Predicate.Condition.checkedEvaluate, ih shape covered]
  | andThen _ _ ihl ihr | orElse _ _ ihl ihr | eager _ _ _ ihl ihr | booleanCompare _ _ _ ihl ihr =>
      simp only [Predicate.Condition.checkedEvaluate, ihl shape.1 covered.left, ihr shape.2 covered.right]

variable (left right : Evaluator)
  (calls : ∀ key, Included (callees key.callee) cells →
    right (state base layout second) key = left (state base layout first) key)
include calls

theorem integer_agrees (term : IntegerOperand) (shape : integerScalar term)
    (covered : Included (Footprint.integer layout callees term) cells) :
    term.evaluate right (state base layout second) = term.evaluate left (state base layout first) := by
  induction term with
  | existing value => exact integerExisting_agrees same base layout callees value shape covered
  | call key => simp only [IntegerOperand.evaluate, calls key covered]
  | indexed => contradiction
  | unary _ _ ih => simp only [IntegerOperand.evaluate, ih shape covered]
  | binary _ _ _ ihl ihr =>
      simp only [IntegerOperand.evaluate, ihl shape.1 covered.left, ihr shape.2 covered.right]

theorem text_agrees (store : TextStore) (term : TextTerm) (shape : textScalar term)
    (covered : Included (Footprint.text layout callees term) cells) :
    term.evaluate store right (state base layout second) = term.evaluate store left (state base layout first) := by
  induction term with
  | literal | reference | argument => rfl
  | image value | characterAt _ value =>
      simp only [TextTerm.evaluate, integer_agrees same base layout callees left right calls value shape covered]
  | slice _ a b =>
      simp only [TextTerm.evaluate,
        integer_agrees same base layout callees left right calls a shape.1 covered.left,
        integer_agrees same base layout callees left right calls b shape.2 covered.right]
  | concatenate _ _ ihl ihr =>
      simp only [TextTerm.evaluate, ihl shape.1 covered.left, ihr shape.2 covered.right]

theorem textBytes_agree (store : TextStore) (term : TextTerm) (shape : textScalar term)
    (covered : Included (Footprint.text layout callees term) cells) :
    term.evaluateBytes store right (state base layout second) = term.evaluateBytes store left (state base layout first) := by
  induction term with
  | concatenate a b ihl ihr =>
      simp only [TextTerm.evaluateBytes, ihl shape.1 covered.left, ihr shape.2 covered.right]
  | literal | reference | argument | image | slice | characterAt =>
      exact congrArg (Option.map TextValue.bytes) (text_agrees same base layout callees left right calls store _ shape covered)

theorem boolean_agrees (term : BooleanOperand) (shape : booleanScalar term)
    (covered : Included (Footprint.boolean layout callees term) cells) :
    term.evaluate right (state base layout second) = term.evaluate left (state base layout first) := by
  induction term with
  | existing value => exact conditionExisting_agrees same base layout callees value shape covered
  | call key => simp only [BooleanOperand.evaluate, calls key covered]
  | scalarCompare _ a b =>
      simp only [BooleanOperand.evaluate,
        integer_agrees same base layout callees left right calls a shape.1 covered.left,
        integer_agrees same base layout callees left right calls b shape.2 covered.right]
  | textCompare relation =>
      simp only [BooleanOperand.evaluate, TextRelation.evaluate,
        textBytes_agree same base layout callees left right calls _ relation.left shape.1 covered.left,
        textBytes_agree same base layout callees left right calls _ relation.right shape.2 covered.right]
      rfl
  | indexed => contradiction
  | grouped _ ih | negated _ ih => simp only [BooleanOperand.evaluate, ih shape covered]
  | shortCircuit _ _ _ ihl ihr | eager _ _ _ ihl ihr =>
      simp only [BooleanOperand.evaluate, ihl shape.1 covered.left, ihr shape.2 covered.right]

theorem actual_agrees (term : ExpressionActual) (shape : actualScalar term)
    (covered : Included (Footprint.actual layout callees term) cells) :
    term.evaluate right (state base layout second) = term.evaluate left (state base layout first) := by
  cases term with
  | integer value =>
      exact congrArg (Option.map Value.integer)
        (integer_agrees same base layout callees left right calls value shape covered)
  | boolean value =>
      exact congrArg (Option.map Value.boolean)
        (boolean_agrees same base layout callees left right calls value shape covered)
  | array => contradiction

end Evaluation
end Silver.ScalarFunctions.Occurrence.ReadEffects.Locality
