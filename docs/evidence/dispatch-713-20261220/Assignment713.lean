import Silver.Increment713

namespace Silver.Dispatch713
open Gaps ReportMatch Defining Compose ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed Predicate ApplicationPackages
open ScalarFunctions.Occurrence.Mixed.Assignments.Native

theorem scalarKind {t ctx p q n} (u : FormalUse t ctx p q n)
    {s : BodyScan} (entry : s.position = p) :
    Basic.kind t ctx s = .scalarAssignment := by
  have target : scalarTarget t ctx s.position = 1 := by
    unfold scalarTarget
    rw [entry]
    simp only [u.endpoint, u.target]
  have hidden : OperationLookup.localHides ctx t s.position {} = true := by
    apply List.any_eq_true.mpr
    exact ⟨.scalarName, by simp [OperationLookup.localTests],
      decide_eq_true (show scalarTarget t ctx s.position ≠ 0 by rw [target]; decide)⟩
  have noCall : ∀ op, ctx.callAfter t s.position op = 0 := by
    intro op
    simp [ParseContext.callAfter, OperationLookup.eval, hidden, Names.operationAfter]
  have noNull : fixedAfter t s.position "null" true = 0 := by
    rw [entry]
    have kinds := u.id
    exact keyword u.start.1 (by decide) (by change n ≠ 110; omega)
  simp [Basic.kind, Basic.Guard.eval, Basic.Guard.output, Basic.Guard.reject, noNull, noCall, target]

theorem finished {t input raw} (ok : (Basic.finish t input raw).scan.position ≠ 0) :
    raw.scan.position ≠ 0 ∧
    (Basic.finish t input raw).scan.position = fixedAfter t raw.scan.position ";" false := by
  unfold Basic.finish at *
  dsimp only at ok ⊢
  split at ok
  · exact False.elim (ok rfl)
  · rename_i progress
    rw [ite_eq_right progress]
    exact ⟨fixedAfter_nonzero (show fixedAfter t raw.scan.position ";" false ≠ 0 from ok), rfl⟩

theorem applied {t ctx cat input v} (ok :
    ((implementation .integer).apply t ctx cat input v).scan.position ≠ 0) :
    ((implementation .integer).apply t ctx cat input v).scan.position = v.after := by
  unfold Body.apply at *
  dsimp only at ok ⊢
  split at ok
  · exact False.elim (ok rfl)
  · rename_i pass
    rw [ite_eq_right pass]
    rfl

theorem acceptedValue {origin bodies flow v}
    (ok : (integerResult origin bodies flow (some v)).after ≠ 0) :
    (integerResult origin bodies flow (some v)).after = v.after := by
  rw [integerResult] at ok ⊢
  split
  · rename_i cond
    rw [ite_eq_left cond] at ok
    exact False.elim (ok rfl)
  · rename_i cond
    rw [ite_eq_right cond] at ok
    split at ok
    · exact False.elim (ok rfl)
    · rfl

theorem valueEnd {file : OriginalFile} {k rows f bounds ctx} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (body : BodyContext f bounds ctx)
    (sources : ArrayWriteNative.Sources file) (cat : Visibility.Catalog) (scan : BodyScan)
    (start : scalarAssignmentStart file.prefixBytes scan = cursor rows 39)
    (ok : (Kind.integer.value (scalarReaders sources) ctx cat scan).after ≠ 0) :
    (Kind.integer.value (scalarReaders sources) ctx cat scan).after = cursor rows 44 := by
  have read := incrementRead src mark body cat ctx.flow (sources.bodies cat)
    (sources.lengths [] ctx) scan.facts
  simp only [Kind.value, scalarReaders, originalReaders, start, read] at ok ⊢
  exact acceptedValue ok

theorem assignAfter {file : OriginalFile} {k rows f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (site : BasicStatement.Site file)
    (body : BodyContext f bounds site.ctx.model)
    (entry : site.before.scan.position = cursor rows 37)
    (ok : site.read.scan.position ≠ 0) : site.read.scan.position = cursor rows 45 := by
  let ctx := site.ctx.model
  let input := site.before
  let cat := site.catalog
  let t := file.prefixBytes
  have u := formalUse (i := 37) (n := 58) src mark body rfl
    (src.head (i := 38) (w := ":=") (word := false) rfl (by decide) (by decide)) (by decide)
  have start : scalarAssignmentStart t input.scan = cursor rows 39 := by
    change fixedAfter file.prefixBytes (nameAfter file.prefixBytes (skipAt file.prefixBytes
      site.before.scan.position)) ":=" false = _
    rw [entry, u.endpoint]
    exact src.token (i := 38) (w := ":=") (word := false) rfl (by decide)
  have pos : site.before.scan.position ≠ 0 := by rw [entry]; exact Nat.succ_ne_zero _
  let readers := scalarReaders site.sources
  let v := Kind.integer.value readers ctx cat input.scan
  let raw := (implementation .integer).apply t ctx cat input v
  have choose : site.read = Basic.finish t input raw := by
    simp only [BasicStatement.Site.read, Basic.dispatchBody, ite_eq_right pos,
      Basic.selected_kind, scalarKind u entry]
    rfl
  rw [choose] at ok ⊢
  obtain ⟨valid, last⟩ := finished ok
  have good : raw.scan.position = v.after := applied valid
  have endpoint : v.after = cursor rows 44 := by
    rw [good] at valid
    exact valueEnd src mark body site.sources cat input.scan start valid
  rw [last, good, endpoint]
  exact src.token (i := 44) (w := ";") (word := false) rfl (by decide)

end Silver.Dispatch713
