import Silver.NameSlots
import Silver.PublicTable
import Silver.Entry

namespace Silver.Installation
open Compose Gaps Defining ReportMatch PublicTable
open ScalarFunctions.Occurrence.Mixed.ProcedureBodyNative

/-- Actual first procedure and formal slots. Preserve the native type and
    effect values without substituting arbitrary dummy metadata. -/
def installedTable (p f : Span) (value : FunctionTypeResult)
    (effects : ProcedureBindings.EffectSummary) : ProcedureBindings.Metadata :=
  ⟨[⟨p.first, p.first + p.count, 1, 1, effects⟩],
   [⟨f.first, f.first + f.count, value.kind, value.bounds, .inputOutput, value.typeId⟩]⟩

theorem header {k tail rows} (h : Layout k tail rows) {s : ParserState}
    (cursorIn : s.position = cursor rows 21) {p : Span}
    (hp : (marks 0 rows)[22]? = some p) :
    let t := natBytes (bytes tail rows)
    procedureNameFirst t s = p.first ∧ procedureNameAfter t s = p.first + p.count ∧
      procedureHeaderOpen t s = cursor rows 24 := by
  obtain ⟨skip, after, endPos⟩ := Gaps.name h (slots k).2.2.1
    (by cases k <;> decide) (by cases k <;> decide) hp
  have keyword := fixed h (i := 21) (s := "procedure") (word := true) rfl (by decide)
  have bracket := fixed h (i := 23) (s := "(") (word := false) rfl (by decide)
  dsimp only
  have first : procedureNameFirst (natBytes (bytes tail rows)) s = p.first := by
    rw [procedureNameFirst, cursorIn]
    exact (congrArg (skipAt _) keyword).trans skip
  have last : procedureNameAfter (natBytes (bytes tail rows)) s = cursor rows 23 := by
    rw [procedureNameAfter, first]
    exact after
  refine ⟨first, last.trans endPos, ?_⟩
  rw [procedureHeaderOpen, last]
  exact bracket

open ScalarFunctions.Initializers.MainPhysical in
theorem direct {k tail rows} (h : Layout k tail rows)
    (accepted : (Single.physicalResults (natBytes (bytes tail rows))).accepts = true) :
    let t := natBytes (bytes tail rows)
    (Single.physicalResults t).procedures = (singleDeclarations t .direct).control.procedures ∧
      (singleDeclarations t .direct).control.position ≠ 0 ∧
      Expressions.ValidText t := by
  obtain ⟨form, chosen⟩ := Single.selected_compile (Single.physicalForms_equations withinWorkBudget)
    (Single.physicalContracts _) accepted
  cases form with
  | direct => exact ⟨chosen.procedures, (Single.readEntry chosen.accepted).1,
      (Single.acceptedForm chosen.accepted).1⟩
  | argument =>
    have bad := chosen.context.2 rfl
    have ctx : Names.readContext (natBytes (bytes tail rows)) =
        ⟨cursor rows 3, true, false, false, false⟩ := (Entry705.header h).1
    rw [ctx] at bad
    contradiction

theorem leading {t : Source} {pos : Nat} {s : String} {word : Bool}
    (ok : fixedAfter t pos s word ≠ 0) (nonempty : 0 < s.toList.length) :
    lowercase (Cursor.byteAt t (skipAt t pos)) = s.toList[0].toNat := by
  unfold fixedAfter at ok
  split at ok
  · contradiction
  · rename_i good
    split at ok
    · rename_i test
      simp only [fixedAt, Bool.and_eq_true, decide_eq_true_eq] at test
      have at0 := test.1.2 ⟨0, by simpa only [List.length_map]⟩
      simpa only [skipAt, ite_eq_right good, Nat.add_zero, List.getElem_map] using at0
    · contradiction

/-- The Small type reader can fail. On success it ends at the right
    parenthesis's leading gap. Neither qualification nor Boolean matches. -/
theorem type_end {k tail rows} (h : Layout k tail rows) (s : ParserState) :
    let t := natBytes (bytes tail rows)
    let v := formalTypeAt t s (cursor rows 28)
    v.after = 0 ∨ v.after = cursor rows 29 := by
  let t := natBytes (bytes tail rows)
  have token : (tokens k)[28]? = some (ascii "small") := rfl
  obtain ⟨p, hp, occ, _⟩ := occurrence (parsed h) ⟨[], rfl⟩ token
  obtain ⟨first, after, width⟩ := Gaps.name h token (by decide) (by decide) hp
  have read : fixedAfter t (cursor rows 28) "small" true ≠ 0 :=
    fun zero => (Nat.succ_ne_zero _) ((fixed h token (word := true) (by decide)).symm.trans zero)
  have close : fixedAfter t (cursor rows 29) ")" false ≠ 0 :=
    (fixed h (i := 29) (s := ")") (word := false) rfl (by decide)).symm ▸
      (show cursor rows 30 ≠ 0 from Nat.succ_ne_zero _)
  have noDot : ¬ QualifiedNames.singleDot t (skipAt t (cursor rows 29)) := by
    intro dot
    have letter := leading close (by decide)
    rw [dot.2.2.1] at letter
    exact (by decide : lowercase 46 ≠ (")".toList[0]).toNat) letter
  have firstGood := occ.1.1
  have nonempty := occ.1.2.2.1
  change skipAt t (cursor rows 28) = p.first at first
  change nameAfter t p.first = cursor rows 29 at after
  change cursor rows 29 = p.first + p.count at width
  have nonzero : ¬ (p.first = 0 ∨ cursor rows 29 ≤ p.first) := by omega
  have ref : (QualifiedNames.read t (cursor rows 28)).after = cursor rows 29 := by
    unfold QualifiedNames.read
    simp only [show QualifiedNames.skip = skipAt by rfl, show QualifiedNames.nameAfter = nameAfter by rfl,
      first, after, ite_eq_right noDot, ite_eq_right nonzero]
  have notBool : fixedAfter t (skipAt t (cursor rows 28)) "boolean" true = 0 := by
    apply Decidable.byContradiction
    intro hit
    have b := leading hit (by decide)
    have s' := leading read (by decide)
    have idem : skipAt t (skipAt t (cursor rows 28)) = skipAt t (cursor rows 28) :=
      QualifiedNames.skip_idempotent _ _
    rw [idem] at b
    exact (by decide : ("small".toList[0]).toNat ≠ ("boolean".toList[0]).toNat) (s'.symm.trans b)
  have endOf := scalarTypeAt_after t s (cursor rows 28)
  rw [ref] at endOf
  change (formalTypeAt t s (cursor rows 28)).after = 0 ∨ (formalTypeAt t s (cursor rows 28)).after = cursor rows 29
  dsimp only [formalTypeAt]
  split
  · dsimp only [functionTypeAt]
    split
    · rename_i good
      exact Or.inr (endOf.resolve_left good)
    · rw [ite_eq_left (Or.inl notBool)]
      exact Or.inl rfl
  · rw [first, after]
    exact Or.inr rfl

theorem parameter {k tail rows} (h : Layout k tail rows) {s : ParserState} {args : Bool}
    (cursorIn : s.position = cursor rows 24) {f : Span} (hf : (marks 0 rows)[24]? = some f)
    (ok : (procedureParametersAt (natBytes (bytes tail rows)) s args).position ≠ 0)
    :
    let t := natBytes (bytes tail rows)
    let value := formalTypeAt t s (cursor rows 28)
    let after := procedureParametersAt t s args
    after.firstProcedureParameter = s.firstProcedureParameter ∧
      after.procedures = ProcedureBindings.appendFormal s.procedures
        ⟨f.first, f.first + f.count, value.kind, value.bounds, .inputOutput, value.typeId⟩ := by
  obtain ⟨skip, after, finish⟩ := Gaps.name h (slots k).2.2.2.1
    (by cases k <;> decide) (by cases k <;> decide) hf
  have colon := fixed h (i := 25) (s := ":") (word := false) rfl (by decide)
  have inp := fixed h (i := 26) (s := "in") (word := true) rfl (by decide)
  have out := fixed h (i := 27) (s := "out") (word := true) rfl (by decide)
  have close := fixed h (i := 29) (s := ")") (word := false) rfl (by decide)
  rw [← cursorIn] at skip
  dsimp only
  rw [← finish]
  exact one_parameter ok skip after colon inp (Nat.succ_ne_zero _) out (Nat.succ_ne_zero _)
    (by
      rcases type_end h s with absent | small
      · exact Or.inl absent
      right
      rw [small]
      exact fun zero => (Nat.succ_ne_zero _) (close.symm.trans zero))

/-- The input cursor and empty prior pool are entry conditions. The
    successful production procedure reader supplies all header guards,
    body and closing-name checks and the append, for any body helpers. -/
theorem install {k tail rows} (h : Layout k tail rows)
    (calls : Calls) (s : ParserState) (args : Bool)
    (cursorIn : s.position = cursor rows 21) (empty : s.procedures = {})
    (ok : (declaration calls (natBytes (bytes tail rows)) s args).position ≠ 0)
    :
    let t := natBytes (bytes tail rows)
    let value := formalTypeAt t (procedureHeaderInitial t s) (cursor rows 28)
    ∃ p f effects, Defining.read (bytes tail rows) = some (entry p f) ∧
      (declaration calls t s args).procedures = installedTable p f value effects := by
  let t := natBytes (bytes tail rows)
  let init := procedureHeaderInitial t s
  obtain ⟨p, hp, _⟩ := procedure_occurrence (parsed h)
  obtain ⟨f, hf, _⟩ := formal_occurrence (parsed h)
  obtain ⟨first, last, bracket⟩ := header h cursorIn hp
  have openPos : procedureHeaderOpen t s ≠ 0 := by rw [bracket]; exact Nat.succ_ne_zero _
  have start : init.position = cursor rows 24 := by
    change (if procedureHeaderOpen t s = 0 then procedureNameAfter t s else procedureHeaderOpen t s) = _
    rw [ite_eq_right openPos, bracket]
  have ordinal : init.firstProcedureParameter = 1 := by
    change (if procedureHeaderOpen t s = 0 then 0 else s.procedures.parameters.length + 1) = _
    rw [ite_eq_right openPos, empty]
    rfl
  obtain ⟨_, good, _, _⟩ := declaration_stages ok
  have params : procedureHeaderParameters t s args = procedureParametersAt t init args :=
    ite_eq_right openPos
  rw [params] at good
  obtain ⟨sliceStart, storage⟩ := parameter h start hf good
  have frameStart : (procedureHeaderFrame t s args).firstProcedureParameter = 1 := by
    change (procedureHeaderParameters t s args).firstProcedureParameter = _
    rw [params, sliceStart, ordinal]
  have stored : (procedureHeaderFrame t s args).procedures =
      ProcedureBindings.appendFormal {} ⟨f.first, f.first + f.count,
        (formalTypeAt t init (cursor rows 28)).kind, (formalTypeAt t init (cursor rows 28)).bounds,
        .inputOutput, (formalTypeAt t init (cursor rows 28)).typeId⟩ := by
    change (procedureHeaderParameters t s args).procedures = _
    rw [params, storage, show init.procedures = {} from empty]
  obtain ⟨effects, put⟩ := installed ok
  refine ⟨p, f, effects, read_of h.alphabet (parsed h) hp hf, ?_⟩
  rw [put, first, last, procedureFormalCount, frameStart, stored]
  rfl

end Silver.Installation
