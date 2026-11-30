module

public import Silver.ScalarExpressionTerminals
public import Silver.ScalarPrecedence

@[expose] public section

/-! Source productions distinguish the two operator levels and require the
maximal tail at each level. The same productions apply to scalar primaries,
array components and array attributes. -/
namespace Silver.ScalarExpression.Precedence

structure TokenAt (text : Source) (position : Nat) (level : Level) (after : Nat) : Prop where
  terminal : BinaryTokenAt text position after
  precedence : AtLevel text position level

theorem operatorAfter_sound {text position level} (present : operatorAfter text position level ≠ 0) :
    TokenAt text position level (operatorAfter text position level) := by
  unfold operatorAfter at present ⊢
  split
  · rename_i accepted
    exact ⟨binaryAfter_sound (by simpa only [accepted, ↓reduceIte] using present), accepted⟩
  · simp_all

theorem TokenAt.complete {text position level after} (token : TokenAt text position level after) :
    operatorAfter text position level = after := by
  simp only [operatorAfter, token.precedence, ↓reduceIte, binaryAfter_complete token.terminal]

theorem operatorAfter_absent {text position level} :
    operatorAfter text position level = 0 ↔ ¬ ∃ after, TokenAt text position level after := by
  constructor
  · rintro absent ⟨after, token⟩
    have bounds := binaryToken_bounds token.terminal
    have equal := token.complete
    omega
  · intro absent
    exact Classical.byContradiction fun present => absent ⟨_, operatorAfter_sound present⟩

structure WordAt (text : Source) (position : Nat) (word : Source) (after : Nat) : Prop where
  positive : 0 < position
  identifier : ∃ bytes, Named.IdentifierAt text position bytes after
  spelling : Named.canonicalName text position after = word

theorem WordAt.bounds {text position word after} (found : WordAt text position word after) :
    position < after ∧ after ≤ text.length + 1 := by
  obtain ⟨_, identifier⟩ := found.identifier
  exact (Named.identifier_bounds identifier).2.2

theorem wordAfter_sound {text position word} (present : wordAfter text position word ≠ 0) :
    WordAt text position word (wordAfter text position word) := by
  unfold wordAfter at present ⊢
  dsimp only at present ⊢
  split
  · rename_i good
    have same : nameAfter text position = Named.identifierEnd text position := by simp [nameAfter, good.1]
    have endGood : Named.identifierEnd text position ≠ 0 := by rw [← same]; omega
    have bounded := Named.identifierEnd_bounds text position endGood
    exact ⟨by omega, (by rw [same]; exact Named.identifierEnd_sound text position endGood),
      (Named.nameIs_iff text position _ word (by omega) (by omega) (by omega)).mp good.2.2⟩
  · simp_all

theorem WordAt.complete {text position word after} (found : WordAt text position word after) :
    wordAfter text position word = after := by
  obtain ⟨_, identifier⟩ := found.identifier
  have bounds := found.bounds
  have positive := found.positive
  have name := (Named.nameIs_iff text position after word (by omega) (by omega) bounds.2).mpr found.spelling
  simp [wordAfter, nameAfter, show position ≠ 0 by omega, Named.identifierEnd_complete identifier, bounds.1, name]

inductive TailAt (text : Source) (level : Level) (Operand : Nat → Parsed → Prop) : Parsed → Parsed → Prop
  | stop {left} : (¬ ∃ after, TokenAt text (skip text left.after) level after) → TailAt text level Operand left left
  | next {left right combined result after} :
      TokenAt text (skip text left.after) level after → Operand after right →
      binary left right (lowercase (Cursor.byteAt text (skip text left.after))) = some combined →
      TailAt text level Operand combined result → TailAt text level Operand left result

theorem TailAt.stopped {text level Operand left result} (tail : TailAt text level Operand left result) :
    ¬ ∃ after, TokenAt text (skip text result.after) level after := by
  induction tail with
  | stop absent => exact absent
  | next _ _ _ _ ih => exact ih

theorem readTail_sound {text level readOperand Operand}
    (operandSound : ∀ position value, position ≤ text.length + 1 →
      readOperand position = some value → Operand position value)
    {left result : Parsed} (parsed : readTail text level readOperand left = some result) :
    TailAt text level Operand left result := by
  rw [readTail] at parsed
  split at parsed
  · rename_i stopped
    cases parsed
    exact .stop (operatorAfter_absent.mp stopped)
  · rename_i present
    have token := operatorAfter_sound present
    have bounds := binaryToken_bounds token.terminal
    split at parsed
    · cases parsed
    · rename_i right rightRead
      split at parsed
      · cases parsed
      · rename_i combined joined
        split at parsed
        · exact .next token (operandSound _ right bounds.2.2 rightRead) joined (readTail_sound operandSound parsed)
        · cases parsed
termination_by text.length + 1 - left.after
decreasing_by assumption

theorem TailAt.bounds {text level Operand}
    (operandBounds : ∀ position value, position ≤ text.length + 1 → Operand position value →
      position < value.after ∧ value.after ≤ text.length + 1)
    {left result : Parsed} (tail : TailAt text level Operand left result) (bounded : left.after ≤ text.length + 1) :
    left.after ≤ result.after ∧ result.after ≤ text.length + 1 := by
  induction tail with
  | stop => exact ⟨Nat.le_refl _, bounded⟩
  | next token right joined _ ih =>
    have operator := binaryToken_bounds token.terminal
    have operand := operandBounds _ _ operator.2.2 right
    have first := skip_bounds text _ bounded
    have finish := binary_result joined
    have rest := ih (by omega)
    omega

theorem TailAt.complete {text level Operand readOperand lower}
    (operandComplete : ∀ position value, lower ≤ position → position ≤ text.length + 1 → Operand position value →
      readOperand position = some value)
    (operandBounds : ∀ position value, position ≤ text.length + 1 → Operand position value →
      position < value.after ∧ value.after ≤ text.length + 1)
    {left result : Parsed} (tail : TailAt text level Operand left result)
    (initial : lower ≤ left.after) (bounded : left.after ≤ text.length + 1) :
    readTail text level readOperand left = some result := by
  induction tail with
  | stop absent =>
    rw [readTail]
    simp only [operatorAfter_absent.mpr absent, ↓reduceIte]
  | next token right joined _ ih =>
    have operator := binaryToken_bounds token.terminal
    have operand := operandBounds _ _ operator.2.2 right
    have first := skip_bounds text _ bounded
    have finish := binary_result joined
    rw [readTail]
    simp only [token.complete, show _ ≠ 0 from Nat.ne_of_gt (Nat.lt_trans operator.1 operator.2.1),
      ↓reduceIte, operandComplete _ _ (by omega) operator.2.2 right, joined]
    split
    · exact ih (by omega) (by omega)
    · omega

end Silver.ScalarExpression.Precedence
