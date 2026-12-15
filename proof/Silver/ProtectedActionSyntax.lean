module

public import Silver.ScalarCallControlEffects
public import Silver.ProtectedActionOperands

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlBlocks

def actionInitializer : (target : Initializers.Target) → target.Operand → Bool
  | .integer .., term => actionInteger term
  | .boolean .., term => actionBoolean term
  | _, _ => false

def actionStatement : Statements.Statement → Bool
  | .null => true
  | .assignment _ rhs => actionExpression rhs.expression
  | _ => false

def actionBlock : Block → Bool
  | .empty => true
  | .basic head rest => actionStatement head && actionBlock rest
  | .conditional arm yes no rest =>
      arm.condition.original.value.entries.isEmpty && actionBoolean arm.condition.original.value.term &&
        actionBlock yes && actionBlock no && actionBlock rest
  | .procedure .. | .iteration .. => false

theorem actionBlock_closed {block : Block} (allowed : actionBlock block = true) :
    block.Silent ∧ block.NoProcedures := by
  induction block with
  | empty => exact ⟨True.intro, True.intro⟩
  | procedure | iteration => contradiction
  | basic head rest ih =>
    obtain ⟨step, tail⟩ := Bool.and_eq_true_iff.mp allowed
    have rest := ih tail
    refine ⟨⟨?_, rest.1⟩, rest.2⟩
    cases head <;> first | trivial | contradiction
  | conditional arm yes no rest left right tail =>
    simp only [actionBlock, Bool.and_eq_true, and_assoc] at allowed
    obtain ⟨_, _, yesAllowed, noAllowed, tailAllowed⟩ := allowed
    exact ⟨⟨(left yesAllowed).1, (right noAllowed).1, (tail tailAllowed).1⟩,
      ⟨(left yesAllowed).2, (right noAllowed).2, (tail tailAllowed).2⟩⟩

end Silver.Packages.ProtectedObjects
