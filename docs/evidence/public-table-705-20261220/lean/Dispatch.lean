import Silver.Small
import Silver.Installation

namespace Silver.Entry705
open Gaps Compose ScalarFunctions ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed

def entered (rows : Rows) : ParserState := {initialState with position := cursor rows 12}

theorem spellingAllowed {t : Source} {p q : Nat} (bound : p ≤ t.length+1)
    (hit : fixedAfter t p "small" true = q) (positive : q ≠ 0) :
    let a := skipAt t p
    a ≠ 0 ∧ a < q ∧ Named.forbiddenName t a q = false ∧
      Named.nameIs t a q (Defining.ascii "integer") = false := by
  have ok : fixedAfter t p "small" true ≠ 0 := hit ▸ positive
  obtain ⟨pos, fit, matched, endAt⟩ := Predicate.fixedAfter_fields bound ok
  rw [hit] at endAt
  have length : "small".toList.length = 5 := by decide
  rw [length] at endAt fit
  have good : Named.nameIs t (skipAt t p) q (Defining.ascii "small") = true := by
    simp only [fixedAt, Bool.and_eq_true, decide_eq_true_eq] at matched
    simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [endAt, Nat.add_sub_cancel_left]; rfl, matched.1.2⟩
  have canonical := (Named.nameIs_iff _ _ _ _ (by omega) (by omega) (by omega)).mp good
  refine ⟨pos, by omega, ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro forbidden
    have bad := (Named.forbiddenName_iff _ _ _ (by omega) (by omega) (by omega)).mp forbidden
    rw [canonical] at bad
    exact (by decide : Defining.ascii "small" ∉ Named.forbiddenNames) bad
  · apply Bool.eq_false_iff.mpr
    intro integer
    have bad := (Named.nameIs_iff _ _ _ _ (by omega) (by omega) (by omega)).mp integer
    rw [canonical] at bad
    exact (by decide : Defining.ascii "small" ≠ Defining.ascii "integer") bad

theorem advances {k tail rows i} {s : String} (h : Layout k tail rows)
    (token : (Defining.tokens k)[i]? = some (Defining.ascii s))
    :
    cursor rows i < cursor rows (i+1) := by
  rw [← h.words] at token
  obtain ⟨pre, piece, rest, _, f, e, _, _, pos, _⟩ := at_token h.gaps token
  omega

attribute [local irreducible] scalarConstraintAt fixedAfter

set_option maxHeartbeats 1000000 in
theorem firstType {k tail rows} (h : Layout k tail rows) :
    (subtypeDeclarationAt (natBytes (bytes tail rows)) (entered rows) false).position ≠ 0 := by
  let t := natBytes (bytes tail rows)
  let s := entered rows
  let d := subtypeDeclarationParts t s
  have pos (i : Nat) : cursor rows i ≠ 0 := Nat.succ_ne_zero _
  have keyword := fixed h (i := 12) (s := "subtype") (word := true) rfl (by decide)
  have small := fixed h (i := 13) (s := "small") (word := true) rfl (by decide)
  have isWord := fixed h (i := 14) (s := "is") (word := true) rfl (by decide)
  have intWord := fixed h (i := 15) (s := "integer") (word := true) rfl (by decide)
  have rng := fixed h (i := 16) (s := "range") (word := true) rfl (by decide)
  have nameBound : cursor rows 13 ≤ t.length + 1 :=
    keyword ▸ fixedAfter_result_bound t (cursor rows 12) "subtype" true (by decide)
  obtain ⟨posName, len, allowed, other⟩ := spellingAllowed nameBound small (pos 14)
  have first : d.first = skipAt t (cursor rows 13) :=
    congrArg (skipAt t) keyword
  have token : (Defining.tokens k)[13]? = some (Defining.ascii "small") := rfl
  obtain ⟨p, hp, _⟩ := Defining.occurrence (parsed h) ⟨[], rfl⟩ token
  obtain ⟨skip, after, _⟩ := Gaps.name h token (by decide) (by decide) hp
  have nameEnd : d.after = cursor rows 14 :=
    (congrArg (nameAfter t) (first.trans skip)).trans after
  have typeEnd : d.typeAfter = cursor rows 16 := by
    have bound : cursor rows 15 ≤ t.length + 1 :=
      isWord ▸ fixedAfter_result_bound t (cursor rows 14) "is" true (by decide)
    change fixedAfter t (skipAt t (fixedAfter t d.after "is" true)) "integer" true = _
    change fixedAfter t (cursor rows 14) "is" true = cursor rows 15 at isWord
    rw [nameEnd, isWord, Predicate.fixedAfter_skipped bound]
    exact intWord
  have range : d.constraint = ⟨cursor rows 20, ⟨0, 9⟩⟩ := by
    change scalarConstraintAt t d.typeAfter s.scalarNames .full s.arrayNames.table = _
    rw [typeEnd]
    exact smallRange h _ _
  have last : d.following = cursor rows 21 := (parts h s rfl).2
  have move : s.position < d.following := by
    rw [last]
    change cursor rows 12 < cursor rows 21
    have a12 := advances h (i := 12) (s := "subtype") rfl
    have a13 := advances h (i := 13) (s := "small") rfl
    have a14 := advances h (i := 14) (s := "is") rfl
    have a15 := advances h (i := 15) (s := "integer") rfl
    have a16 := advances h (i := 16) (s := "range") rfl
    have a17 := advances h (i := 17) (s := "0") rfl
    have a18 := advances h (i := 18) (s := "..") rfl
    have a19 := advances h (i := 19) (s := "9") rfl
    have a20 := advances h (i := 20) (s := ";") rfl
    exact Nat.lt_trans a12 (Nat.lt_trans a13 (Nat.lt_trans a14 (Nat.lt_trans a15 (Nat.lt_trans a16 (Nat.lt_trans a17 (Nat.lt_trans a18 (Nat.lt_trans a19 a20)))))))
  have permit : newNameAllowed t s d.first d.after false = true := by
    rw [first, nameEnd]
    have good : decide (skipAt t (cursor rows 13) ≠ 0 ∧ cursor rows 14 > skipAt t (cursor rows 13)) = true :=
      decide_eq_true ⟨posName, len⟩
    have bare : lookupName t s.names (skipAt t (cursor rows 13)) (cursor rows 14) = 0 := by
      simp [s, entered, initialState, lookupName, lookupFrom, lookupList]
    have visible : formalHides t s (skipAt t (cursor rows 13)) (cursor rows 14) = false := by
      simp [s, entered, initialState, formalHides]
    simp only [newNameAllowed, good, allowed, bare, visible]
    rfl
  have notInt : Named.nameIs t d.first d.after ("integer".toList.map Char.toNat) = false := by
    rw [first, nameEnd]
    exact other
  have missing : lookupName t s.names d.typeFirst d.typeAfter = 0 := by
    simp [s, entered, initialState, lookupName, lookupFrom, lookupList]
  have shadow : formalHides t s d.typeFirst d.typeAfter = false := by
    simp [s, entered, initialState, formalHides]
  have finished : fixedAfter t d.typeAfter "range" true = cursor rows 17 := by
    rw [typeEnd]
    exact rng
  change (subtypeDeclarationAt t s false).position ≠ 0
  unfold subtypeDeclarationAt
  dsimp only
  generalize hd : subtypeDeclarationParts t s = parsed'
  rw [show parsed' = d from hd.symm]
  simp only [permit, notInt, finished, missing, shadow, Nat.not_le.mpr move]
  simp only [typeEnd, range, pos]
  change d.following ≠ 0
  rw [last]
  exact pos _


theorem otherWord {t : Source} {p : Nat} {x y : String}
    (ok : fixedAfter t p x true ≠ 0)
    (hx : 0 < x.toList.length) (hy : 0 < y.toList.length)
    (diff : x.toList[0].toNat ≠ y.toList[0].toNat) :
    fixedAfter t p y true = 0 := by
  apply Decidable.byContradiction
  intro hit
  exact diff ((Installation.leading ok hx).symm.trans (Installation.leading hit hy))

theorem noArray {t : Source} {s : ParserState} (args : Bool)
    (missing : fixedAfter t s.position "type" true = 0) :
    (arrayTypeDeclarationAt t s args).position = 0 := by
  have start : fixedAfter t (fixedAfter t (fixedAfter t
      (nameAfter t (skipAt t (fixedAfter t s.position "type" true))) "is" true)
      "array" true) "(" false = 0 := by
    rw [missing]
    simp [skipAt, nameAfter]
  unfold arrayTypeDeclarationAt
  dsimp only
  rw [ite_eq_left (Or.inl start)]
  rfl

attribute [local irreducible] subtypeDeclarationAt arrayTypeDeclarationAt
  ProcedureBodyNative.declaration FunctionBodyNative.declaration

open MainDispatch in
theorem chooses {k tail rows} (h : Layout k tail rows)
    (fn : FunctionBodyNative.Calls) (pr : ProcedureBodyNative.Calls)
    {α : Type} (object : α → ParserState) (read : ObjectKind → Option α) :
    let t := natBytes (bytes tail rows)
    let s := entered rows
    fixedAfter t s.position "begin" true = 0 ∧
    choose fn pr t s false object read = some (.typeDecl .subtype (subtypeDeclarationAt t s false)) := by
  let s := entered rows
  let t := natBytes (bytes tail rows)
  have head : fixedAfter t s.position "subtype" true ≠ 0 :=
    fun zero => Nat.succ_ne_zero _ ((fixed h (i := 12) (s := "subtype")
      (word := true) rfl (by decide)).symm.trans zero)
  have noFn : (FunctionBodyNative.declaration fn t s false).position = 0 := by
    apply Decidable.byContradiction
    intro success
    exact (FunctionBodyNative.declaration_stages success).1
      (.inl (otherWord head (by decide) (by decide) (by decide)))
  have noPr : (ProcedureBodyNative.declaration pr t s false).position = 0 := by
    apply Decidable.byContradiction
    intro success
    exact (ProcedureBodyNative.declaration_stages success).1
      (.inl (otherWord head (by decide) (by decide) (by decide)))
  have noArr := noArray (t := t) (s := s) false (otherWord head (by decide) (by decide) (by decide))
  refine ⟨otherWord head (by decide) (by decide) (by decide), ?_⟩
  have yes : (subtypeDeclarationAt t s false).position ≠ 0 := firstType h
  change choose fn pr t s false object read = _
  simp only [choose, arms, select, project, candidate, Choice.control,
    noFn, noPr, noArr, yes, ne_eq, not_false_eq_true, not_true_eq_false, ↓reduceIte]
  rfl

end Silver.Entry705
