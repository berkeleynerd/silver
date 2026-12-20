import Silver.LayoutLexical
import Silver.ScalarInitializerMainSingle

/-! Recovery of the cursor immediately before the first declaration. -/
namespace Silver.Entry705
open Names

/-- Two successful word reads at the same cursor agree at every common byte. -/
theorem agree {t : Source} {p : Nat} {s v : String}
    (a : Names.take t p s true ≠ 0) (b : Names.take t p v true ≠ 0)
    (i : Nat) (is : i < s.toList.length) (iv : i < v.toList.length) :
    s.toList[i].toNat = v.toList[i].toNat := by
  have atByte : ∀ w : String, Names.take t p w true ≠ 0 →
      ∀ h : i < w.toList.length,
        lowercase (Cursor.byteAt t (Cursor.triviaPosition t p + i)) = w.toList[i].toNat := by
    intro w ok h
    unfold Names.take at ok
    split at ok
    · contradiction
    split at ok
    · rename_i hit
      simp only [Names.fixedAt, Bool.and_eq_true, decide_eq_true_eq] at hit
      have same := hit.1.2 ⟨i, by simpa only [List.length_map]⟩
      simpa only [List.getElem_map] using same
    · contradiction
  exact (atByte s a is).symm.trans (atByte v b iv)

theorem advance {t : Source} {a b : State} (pos : a.context.after ≠ 0)
    (bound : a.context.after ≤ t.length + 1) (more : a.complete = false)
    (step : contextStep t a 0 0 = b) (next : b.context.after ≠ 0) :
    contextTail t a 0 0 = contextTail t b 0 0 := by
  rw [contextTail]
  simp only [bound, pos, more, step, next, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]

/-- The next token starts with p. Neither another with-clause nor a
    use-clause can consume it. The IO name cannot also be Silver_Arguments. -/
theorem context {t : Source} {p q r : Nat}
    (w : Names.take t 1 "with" true = p) (wp : p ≠ 0)
    (i : Names.take t p "silver_io" true = q) (ip : q ≠ 0)
    (s : Names.take t q ";" false = r) (sp : r ≠ 0)
    (stop : Names.take t r "procedure" true ≠ 0) :
    readContext t = ⟨r, true, false, false, false⟩ := by
  have hi : Names.take t p "silver_io" true ≠ 0 := i ▸ ip
  have noArgs : Names.take t p "silver_arguments" true = 0 := by
    apply Decidable.byContradiction
    intro alt
    exact (by decide : ("silver_io".toList[7]).toNat ≠ ("silver_arguments".toList[7]).toNat)
      (agree hi alt 7 (by decide) (by decide))
  have noWith : Names.take t r "with" true = 0 := by
    apply Decidable.byContradiction
    intro alt
    exact (by decide : ("procedure".toList[0]).toNat ≠ ("with".toList[0]).toNat)
      (agree stop alt 0 (by decide) (by decide))
  have noUse : Names.take t r "use" true = 0 := by
    apply Decidable.byContradiction
    intro alt
    exact (by decide : ("procedure".toList[0]).toNat ≠ ("use".toList[0]).toNat)
      (agree stop alt 0 (by decide) (by decide))
  have one : 1 ≤ t.length + 1 := Nat.le_add_left _ _
  have bp : p ≤ t.length + 1 := w ▸ take_bound t 1 "with" true one (by decide)
  have bq : q ≤ t.length + 1 := i ▸ take_bound t p "silver_io" true bp (by decide)
  have br : r ≤ t.length + 1 := s ▸ take_bound t q ";" false bq (by decide)
  let a : State := ⟨⟨p, false, false, false, false⟩, .withName, false⟩
  let b : State := ⟨⟨q, true, false, false, false⟩, .withSeparator, false⟩
  let c : State := ⟨⟨r, true, false, false, false⟩, .clauseStart, false⟩
  let d : State := {c with complete := true}
  have first : contextStep t initialState 0 0 = a := by
    simp [contextStep, initialState, a, w, wp]
  have second : contextStep t a 0 0 = b := by
    simp [contextStep, a, b, wp, i, ip, noArgs]
  have third : contextStep t b 0 0 = c := by
    simp [contextStep, b, c, ip, s, sp]
  have last : contextStep t c 0 0 = d := by
    simp [contextStep, c, d, sp, noWith, noUse]
  change contextTail t initialState 0 0 = _
  rw [advance (a := initialState) (by decide) one rfl first wp, advance wp bp rfl second ip,
      advance ip bq rfl third sp, advance sp br rfl last sp, contextTail]
  simp [d, c, br, sp]


open Gaps
open ScalarFunctions.Initializers.MainPhysical in
/-- The first twelve token slots select the direct header. No bound on the
    total byte count, and no premise on the outcome of declaration parsing. -/
theorem header {k tail rows} (h : Layout k tail rows) :
    let text := (bytes tail rows).map UInt8.toNat
    readContext text = ⟨cursor rows 3, true, false, false, false⟩ ∧
    singleHeader text false = cursor rows 12 ∧ singleHeader text true = 0 := by
  have pos (i : Nat) : cursor rows i ≠ 0 := Nat.succ_ne_zero _
  have t0 := fixed h (i := 0) (s := "with") (word := true) rfl (by decide)
  have t1 := fixed h (i := 1) (s := "silver_io") (word := true) rfl (by decide)
  have t2 := fixed h (i := 2) (s := ";") (word := false) rfl (by decide)
  have t3 := fixed h (i := 3) (s := "procedure") (word := true) rfl (by decide)
  have t4 := fixed h (i := 4) (s := "main") (word := true) rfl (by decide)
  have t5 := fixed h (i := 5) (s := "is") (word := true) rfl (by decide)
  have t6 := fixed h (i := 6) (s := "pragma") (word := true) rfl (by decide)
  have t7 := fixed h (i := 7) (s := "spark_mode") (word := true) rfl (by decide)
  have t8 := fixed h (i := 8) (s := "(") (word := false) rfl (by decide)
  have t9 := fixed h (i := 9) (s := "on") (word := true) rfl (by decide)
  have t10 := fixed h (i := 10) (s := ")") (word := false) rfl (by decide)
  have t11 := fixed h (i := 11) (s := ";") (word := false) rfl (by decide)

  have head := context (t := (bytes tail rows).map UInt8.toNat) (p := cursor rows 1)
      (q := cursor rows 2) (r := cursor rows 3) t0 (pos _) t1 (pos _) t2 (pos _)
      (show Compose.fixedAfter ((bytes tail rows).map UInt8.toNat) (cursor rows 3) "procedure" true ≠ 0 from
        by rw [t3]; exact pos 4)
  refine ⟨head, ?_, ?_⟩
  · simp [singleHeader, contextAfter, head, ApplicationPackageNames.sparkPragmaAfter, t3, t4, t5, t6, t7, t8, t9, t10, t11]
  · simp only [singleHeader, contextAfter, head, ApplicationPackageNames.sparkPragmaAfter]
    rfl

end Silver.Entry705
