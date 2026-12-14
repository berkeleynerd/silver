module

public import Silver.ProtectedWhyOrder

@[expose] public section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
open ImageModel ImageModel.JSON

/-! Read_Model exits on a C result outside 0 .. 255. The spelling of the
producer document gives this range for every byte, including unselected
theories, raw high bytes and escaped non-ASCII characters. -/

def Bytes (cs : List Nat) := ∀ c ∈ cs, c ≤ 255

private theorem joined {x y : List Nat} (a : Bytes x) (b : Bytes y) : Bytes (x ++ y) := by
  intro c member
  exact (List.mem_append.mp member).elim (a c) (b c)

private theorem space {cs} (h : ScannerNative.Whitespace cs) : Bytes cs := by
  intro c member
  have := h c member
  omega

private theorem integer {cs} (h : IntegerToken cs) : Bytes cs := by
  cases h with
  | zero | negativeZero => unfold Bytes; decide
  | positive first rest firstOK digits | negative first rest firstOK digits =>
    unfold Bytes
    simp only [List.forall_mem_cons]
    have tail : ∀ c ∈ rest, c ≤ 255 := by
      intro c m
      have := digits c m
      omega
    exact by first | exact ⟨by omega, tail⟩ | exact ⟨by decide,by omega,tail⟩

private theorem hex {n} (h : Core.hexadecimal n < 16) : n ≤ 255 := by
  unfold Core.hexadecimal at h
  repeat' split at h
  all_goals omega

private theorem encoded {n cs} (h : CodeUnitEncoding n cs) : Bytes cs := by
  cases h with
  | plain code _ byte => simpa [Bytes] using byte
  | short item code meaning =>
    unfold ScannerNative.shortEscape at meaning
    split at meaning <;> first | contradiction | simp [Bytes]
  | unicode a b c d ha hb hc hd =>
    simp [Bytes, hex ha, hex hb, hex hc, hex hd]

private theorem content {chars cs} (h : CodeUnitContent chars cs) : Bytes cs := by
  induction h with
  | nil => simp [Bytes]
  | cons _ _ _ _ h _ ih => exact joined (encoded h) ih

mutual

private theorem valueBytes {v cs} (h : CodeUnitSpelling v cs) : Bytes cs := by
  cases h with
  | null | true | false => unfold Bytes; decide
  | number _ n => exact integer n
  | string _ _ text => exact joined (joined (by unfold Bytes; decide) (content text)) (by unfold Bytes; decide)
  | array _ _ a => exact joined (joined (by unfold Bytes; decide) (elements a)) (by unfold Bytes; decide)
  | object _ _ o => exact joined (joined (by unfold Bytes; decide) (members o)) (by unfold Bytes; decide)

private theorem elements {v cs} (h : CodeUnitElements v cs) : Bytes cs := by
  cases h with
  | empty _ ws => exact space ws
  | single _ _ _ _ before item after => exact joined (joined (space before) (valueBytes item)) (space after)
  | more _ _ _ _ _ _ _ before item between tail =>
    exact joined (joined (joined (joined (space before) (valueBytes item)) (space between))
      (by unfold Bytes; decide)) (elements tail)

private theorem members {v cs} (h : CodeUnitMembers v cs) : Bytes cs := by
  cases h with
  | empty _ ws => exact space ws
  | single _ _ _ _ _ _ _ _ before name l r item after =>
    exact joined (joined (joined (joined (joined (joined (joined (joined
      (space before) (by unfold Bytes; decide)) (content name)) (by unfold Bytes; decide))
      (space l)) (by unfold Bytes; decide)) (space r)) (valueBytes item)) (space after)
  | more _ _ _ _ _ _ _ _ _ _ _ before name l r item between tail =>
    exact joined (joined (joined (joined (joined (joined (joined (joined (joined (joined
      (space before) (by unfold Bytes; decide)) (content name)) (by unfold Bytes; decide))
      (space l)) (by unfold Bytes; decide)) (space r)) (valueBytes item)) (space between))
      (by unfold Bytes; decide)) (members tail)

end

theorem document_bytes {cs} (d : Document cs) : Bytes cs := by
  rw [d.bytesOf]
  exact joined (joined (space d.syntaxTree.leadingSpace) (valueBytes d.syntaxTree.original_spelling))
    (space d.syntaxTree.trailingSpace)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
