import Silver.Assignment713

namespace Silver.Dispatch713
open Gaps ReportMatch Defining Compose ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed ApplicationPackages
open Predicate hiding below
open Predicate.BodyNative
open ControlNative ControlNative.Ordinary

/-- In the ranked reader a failed rank test gives the invalid position.
    A successful recursive result therefore came from the actual child. -/
theorem belowSuccess {file : OriginalFile} {p : OriginalBody file} {site routine scope before}
    (ok : (below file site p.nativeRead routine scope before).scan.position ≠ 0) :
    below file site p.nativeRead routine scope before = p.actual routine scope before := by
  dsimp only [below] at ok ⊢
  split at ok
  · rename_i good
    exact ite_eq_left good
  · exact False.elim (ok rfl)

theorem tailStopped {file} (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope)
    (before : ApplicationScan) (stop : BodyStop) (ok : before.scan.position ≠ 0)
    (ends : atBodyStop scope.text before.scan.position stop = true) :
    p.actual (.tail stop) scope before = before := by
  rw [p.tail_equation]
  change p.nativeRead ⟨.tailModel stop, scope, before⟩ = _
  rw [p.nativeRead_eq]
  change model _ _ tailModelBody = _
  rw [tail_eq]
  simp only [ok, ends, ↓reduceIte]

/-- Exactly one statement precedes the requested terminator. -/
theorem readStopped {file} (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope)
    (before : ApplicationScan) (stop : BodyStop) {q}
    (once : (p.actual .statement scope before).scan.position ≠ 0 →
      (p.actual .statement scope before).scan.position = q)
    (ends : atBodyStop scope.text q stop = true)
    (ok : (p.actual (.read stop) scope before).scan.position ≠ 0) :
    (p.actual (.read stop) scope before).scan.position = q := by
  let parent : Invocation := ⟨.read stop, scope, before⟩
  let next := p.actual .statement scope before
  have eq : p.actual (.read stop) scope before =
      if next.scan.position = 0 then Basic.invalid next else
      below file parent p.nativeRead (.tail stop) scope next := by
    change p.nativeRead parent = _
    rw [p.nativeRead_eq]
    change execute _ _ readFunction = _
    rw [read_eq]
    dsimp only [OriginalBody.recursive]
    rw [show below file parent p.nativeRead .statement scope before = next
      from below_stage (by simp [Routine.nativeRank])]
  rw [eq] at ok ⊢
  by_cases first : next.scan.position = 0
  · rw [ite_eq_left first] at ok
    exact False.elim (ok rfl)
  rw [ite_eq_right first] at ok ⊢
  have done : next.scan.position = q := once first
  rw [belowSuccess ok, tailStopped p scope next stop first (done.symm ▸ ends)]
  exact done

theorem afterEnd {t p} (good : fixedAfter t p "end" true ≠ 0) :
    fixedAfter t p "elsif" true = 0 ∧ fixedAfter t p "else" true = 0 := by
  constructor
  · apply Decidable.byContradiction
    intro other
    exact (by decide : ("end".toList[1]).toNat ≠ ("elsif".toList[1]).toNat)
      (Entry705.agree (t := t) (p := p) (s := "end") (v := "elsif") good other 1 (by decide) (by decide))
  · apply Decidable.byContradiction
    intro other
    exact (by decide : ("end".toList[1]).toNat ≠ ("else".toList[1]).toNat)
      (Entry705.agree (t := t) (p := p) (s := "end") (v := "else") good other 1 (by decide) (by decide))

theorem alternativeAtEnd {file} (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope)
    (before : ApplicationScan) (ends : fixedAfter scope.text before.scan.position "end" true ≠ 0) :
    p.actual .alternative scope before = before := by
  change p.nativeRead ⟨.alternative, scope, before⟩ = _
  rw [p.nativeRead_eq]
  change execute _ _ alternativeFunction = _
  rw [alternative_eq]
  obtain ⟨noElsif, noElse⟩ := afterEnd ends
  simp only [alternative, noElsif, noElse, ends, fixedAfter_nonzero ends, ne_eq, not_true_eq_false, not_false_eq_true,
    ↓reduceIte]

end Silver.Dispatch713
