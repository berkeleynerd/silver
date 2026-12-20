module

public import Silver.LocalInputSourcePrefix
public import Silver.NamedDisjoint
public import Silver.ApplicationPackageImportMeaning

@[expose] public section

namespace Silver.LocalInput.Scanner
open ApplicationPackageImport

set_option maxHeartbeats 1000000

variable {text : Source}

private theorem takeIdentifier {start : Nat} (word : String) (positive : 1 ≤ start)
    (bound : start ≤ text.length + 1)
    (nonzero : Named.identifierEnd text (Cursor.triviaPosition text start) ≠ 0)
    (matched : Named.nameIs text (Cursor.triviaPosition text start)
      (Named.identifierEnd text (Cursor.triviaPosition text start)) (word.toList.map Char.toNat) = true) :
    Names.take text start word true = Named.identifierEnd text (Cursor.triviaPosition text start) := by
  let first := Cursor.triviaPosition text start
  let last := Named.identifierEnd text first
  have p := Cursor.triviaPosition_bounds text start positive bound
  obtain ⟨bytes, parsed⟩ := Named.identifierEnd_sound text first nonzero
  have ends : first < last ∧ last ≤ text.length + 1 := Named.identifierEnd_bounds text first nonzero
  change Named.nameIs text first last _ = true at matched
  simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at matched
  have length : first + word.toList.length = last := by
    have size := matched.1
    simp only [List.length_map] at size
    omega
  have atToken : Names.fixedAt text first word true = true := by
    simp only [Names.fixedAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_, matched.2⟩, ?_⟩
    · rw [List.length_map]
      omega
    · rw [List.length_map, length]
      exact Named.identifier_maximal parsed
  change (if start = 0 then 0 else if Names.fixedAt text first word true then
    first + word.toList.length else 0) = last
  rw [ite_eq_right (by omega), ite_eq_left atToken, length]

theorem Prefix.noSeparators (h : Prefix text) :
    Names.take text (ioAfter text) "," false = 0 ∧ Names.take text (ioAfter text) ";" false = 0 := by
  have no (s : String) (index : 0 < (s.toList.map Char.toNat).length)
      (different : (s.toList.map Char.toNat)[0] ≠ 46) :
      Names.take text (ioAfter text) s false = 0 := by
    have bad : Names.fixedAt text (dot text) s false ≠ true := by
      intro ok
      simp only [Names.fixedAt, Bool.and_eq_true, decide_eq_true_eq] at ok
      have first := ok.1.2 ⟨0, index⟩
      rw [Nat.add_zero, h.dotByte] at first
      exact different first.symm
    unfold dot at bad
    unfold Names.take
    rw [ite_eq_right h.ioOK, ite_eq_right bad]
  exact ⟨no "," (by decide) (by decide), no ";" (by decide) (by decide)⟩

/-- The dot after the complete parent identifier rejects both separators.
Discovery therefore cannot ask the driver to read sibling application files. -/
theorem Prefix.noPackage (h : Prefix text) {fuel : Nat} (enough : text.length + 2 ≤ fuel) :
    Model.imported modelCalls fuel text = some [] := by
  have first : 1 ≤ withFirst text := (Cursor.triviaPosition_bounds text 1 (by decide) (by omega)).1
  have after : withFirst text < withAfter text ∧ withAfter text ≤ text.length + 1 :=
    Named.identifierEnd_bounds text _ h.withOK
  have second : withAfter text ≤ ioFirst text :=
    (Cursor.triviaPosition_bounds text _ (by omega) after.2).1
  have skip1 : modelCalls.skip text 1 = withFirst text := rfl
  have skip2 : modelCalls.skip text (withAfter text) = ioFirst text := by
    change Compose.skipAt text _ = _
    rw [Compose.skipAt, ite_eq_right h.withOK]; rfl
  have name1 : modelCalls.nameAfter text (withFirst text) = withAfter text := by
    change Compose.nameAfter text _ = _
    rw [Compose.nameAfter, ite_eq_right (by omega)]; rfl
  have name2 : modelCalls.nameAfter text (ioFirst text) = ioAfter text := by
    change Compose.nameAfter text _ = _
    rw [Compose.nameAfter, ite_eq_right (by omega)]; rfl
  have comma : modelCalls.take text (ioAfter text) (.symbol ",") = 0 := h.noSeparators.1
  have semi : modelCalls.take text (ioAfter text) (.symbol ";") = 0 := h.noSeparators.2
  have bad (withClause : Bool) :
      Model.innerStep modelCalls text withClause ⟨withAfter text, {}⟩ = .reject := by
    simp only [Model.innerStep, skip2, name2, comma, semi, decide_true, Bool.and_self,
      Bool.or_true, ↓reduceIte]
  have legal := h.valid
  unfold Names.ValidText at legal
  cases fuel with
  | zero => omega
  | succ fuel =>
    have word : modelCalls.nameIs text (withFirst text) (withAfter text) "with" = true := h.withWord
    rw [Model.imported, ite_eq_right (by omega)]
    change (match Model.outerLoop modelCalls text (fuel+1) (fuel+1) ⟨1, {}⟩ with
            | none => none
            | some (.error _) => some []
            | some (.ok result) =>
              if result.candidate.first = 0 then some []
              else some ((text.drop (result.candidate.first - 1)).take
                (result.candidate.after - result.candidate.first))) = some []
    rw [Model.outerLoop, Model.outerStep]
    simp only [skip1, name1, word, show 0 < withFirst text from first, after.1, decide_true,
      Bool.and_self, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [Model.innerLoop, bad]

/-- The null profile begins with procedure, which cannot spell with. -/
theorem Prefix.noNull (h : Prefix text) : Silver.accepts text = false := by
  have mismatch : Cursor.tokenAt text (withFirst text) .procedureKeyword = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have w := h.withWord
    simp only [Named.nameIs, Cursor.tokenAt, Bool.and_eq_true, decide_eq_true_eq] at w ok
    have p : lowercase (Cursor.byteAt text (withFirst text)) = 112 := ok.1.2 ⟨0, by decide⟩
    have other : lowercase (Cursor.byteAt text (withFirst text)) = 119 := w.2 ⟨0, by decide⟩
    omega
  have suffix := Cursor.suffixMatches_correspondence text 1 requiredTokens (by decide) (by omega)
  rw [show Cursor.remaining text 1 = text by simp [Cursor.remaining]] at suffix
  unfold Silver.accepts
  rw [← suffix, requiredTokens, Cursor.suffixMatches]
  simp only [withFirst] at mismatch
  simp only [mismatch, Bool.false_and, Bool.and_false]

/-- After with Silver_IO the ordinary sequential context reader also requires
a comma or semicolon, in both the argument and direct forms. -/
theorem Prefix.noContext (h : Prefix text) (arguments : Bool) :
    Names.contextAfter text arguments = 0 := by
  have after : withFirst text < withAfter text ∧ withAfter text ≤ text.length + 1 :=
    Named.identifierEnd_bounds text _ h.withOK
  have io : ioFirst text < ioAfter text ∧ ioAfter text ≤ text.length + 1 :=
    Named.identifierEnd_bounds text _ h.ioOK
  have w : Names.take text 1 "with" true = withAfter text :=
    takeIdentifier "with" (by decide) (by omega) h.withOK h.withWord
  have i : Names.take text (withAfter text) "silver_io" true = ioAfter text :=
    takeIdentifier "silver_io" (by omega) after.2 h.ioOK h.ioWord
  let start : Names.State := {context := {after := withAfter text}, mode := .withName}
  have first : Names.contextStep text Names.initialState 0 0 = start := by
    simp [Names.contextStep, Names.initialState, start, w, h.withOK]
  let next := Names.contextStep text start 0 0
  have moved : next.context.after = ioAfter text ∧ next.mode = .withSeparator ∧ next.complete = false := by
    simp [next, Names.contextStep, start, h.withOK, i, h.ioOK]
  have last : Names.contextStep text next 0 0 = Names.invalidState := by
    simp [Names.contextStep, moved.1, moved.2.1, moved.2.2, h.ioOK, h.noSeparators.1, h.noSeparators.2]
  have failed : Names.readContext text = Names.invalidContext := by
    change Names.contextTail text Names.initialState 0 0 = _
    rw [Names.contextTail, first]
    simp only [Names.initialState, start, Nat.le_add_left, Nat.one_ne_zero, h.withOK,
      Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    change Names.contextTail text start 0 0 = _
    rw [Names.contextTail]
    simp only [show start.context.after = withAfter text from rfl, after.2, h.withOK,
      show start.complete = false from rfl, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    change (if next.context.after = 0 then Names.invalidContext else Names.contextTail text next 0 0) = _
    rw [ite_eq_right (moved.1 ▸ h.ioOK), Names.contextTail, last]
    simp [Names.invalidState, moved.2.2]
  simp [Names.contextAfter, failed, Names.invalidContext]

end Silver.LocalInput.Scanner
