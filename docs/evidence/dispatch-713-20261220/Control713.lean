import Silver.Rank713

namespace Silver.Dispatch713
open Gaps ReportMatch Defining Compose ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed ApplicationPackages
open Predicate hiding below
open Predicate.BodyNative ControlNative ControlNative.Ordinary

theorem assignmentStatement {file : OriginalFile} {k rows f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope)
    (original : scope.text = file.prefixBytes) (body : BodyContext f bounds (p.native scope).model)
    (before : ApplicationScan) (entry : before.scan.position = cursor rows 37)
    (ok : (p.actual .statement scope before).scan.position ≠ 0) :
    (p.actual .statement scope before).scan.position = cursor rows 45 := by
  have code : lowercase (Cursor.byteAt file.prefixBytes (ScalarExpression.skip file.prefixBytes
      (cursor rows 37))) = initialLetter k := src.head (i := 37) (w := formalName k) (word := true)
        rfl (by cases k <;> decide) (by cases k <;> decide)
  have letter := initialLetter_eq k
  have noIf : fixedAfter scope.text before.scan.position "if" true = 0 := by
    rw [original, entry]
    exact keyword code (by decide) (by change initialLetter k ≠ 105; omega)
  have noFor : fixedAfter scope.text before.scan.position "for" true = 0 := by
    rw [original, entry]
    exact keyword code (by decide) (by change initialLetter k ≠ 102; omega)
  have pos : before.scan.position ≠ 0 := by rw [entry]; exact Nat.succ_ne_zero _
  have choose : p.actual .statement scope before = (p.site scope before).read := by
    rw [p.statement_equation, dispatch_eq]
    simp only [pos, noIf, noFor, ne_eq, not_true_eq_false, ↓reduceIte]
    rfl
  rw [choose] at ok ⊢
  exact assignAfter src mark (p.site scope before) body entry ok

theorem armEnd {file : OriginalFile} {k rows f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope)
    (original : scope.text = file.prefixBytes) (body : BodyContext f bounds (p.native scope).model)
    (parent : Invocation) (before : ApplicationScan) (entry : before.scan.position = cursor rows 37)
    (ok : (below file parent p.nativeRead (.read .arm) scope before).scan.position ≠ 0) :
    (below file parent p.nativeRead (.read .arm) scope before).scan.position = cursor rows 45 := by
  have actual := belowSuccess ok
  rw [actual] at ok ⊢
  apply readStopped p scope before .arm (assignmentStatement src mark p scope original body before entry) _ ok
  apply decide_eq_true
  right; right
  rw [original, src.token (i := 45) (w := "end") (word := true) rfl (by decide)]
  exact Nat.succ_ne_zero _

theorem noAlternate {file : OriginalFile} {k rows} (src : Script k rows file.prefixBytes)
    (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope)
    (original : scope.text = file.prefixBytes)
    (parent : Invocation) (before : ApplicationScan) (entry : before.scan.position = cursor rows 45)
    (ok : (below file parent p.nativeRead .alternative scope before).scan.position ≠ 0) :
    (below file parent p.nativeRead .alternative scope before).scan.position = cursor rows 45 := by
  have ends : fixedAfter scope.text before.scan.position "end" true ≠ 0 := by
    rw [original, entry, src.token (i := 45) (w := "end") (word := true) rfl (by decide)]
    exact Nat.succ_ne_zero _
  rw [belowSuccess ok, alternativeAtEnd p scope before ends, entry]

theorem ifStatement {file : OriginalFile} {k rows f bounds} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope)
    (original : scope.text = file.prefixBytes) (body : BodyContext f bounds scope.ctx)
    (native : BodyContext f bounds (p.native scope).model)
    (before : ApplicationScan) (entry : before.scan.position = cursor rows 32)
    (ok : (p.actual .statement scope before).scan.position ≠ 0) :
    (p.actual .statement scope before).scan.position = cursor rows 48 := by
  let parent : Invocation := ⟨.conditional, scope, before⟩
  let run := below file parent p.nativeRead
  let calls := p.recursive run
  let a := arm calls scope before "if"
  have start : fixedAfter scope.text before.scan.position "if" true ≠ 0 := by
    rw [original, entry, src.token (i := 32) (w := "if") (word := true) rfl (by decide)]
    exact Nat.succ_ne_zero _
  have choose : p.actual .statement scope before = conditional calls scope before := by
    rw [p.statement_equation, dispatch_eq]
    simp only [fixedAfter_nonzero start, ite_eq_left start, ↓reduceIte]
    change p.nativeRead parent = _
    rw [p.nativeRead_eq]
    exact conditional_eq calls {scope, before}
  rw [choose] at ok ⊢
  obtain ⟨good, read, neg, _, accepted⟩ := conditional_accepted ok
  have yes := positiveAt src mark body original p run before entry
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) good))
  have thenEnd : a.yes.scan.position = cursor rows 45 :=
    armEnd src mark p scope original native parent a.positive yes
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) read))
  have last : a.joined.scan.position = cursor rows 45 :=
    noAlternate src p scope original parent a.negative thenEnd neg
  rw [accepted]
  change fixedAfter scope.text (fixedAfter scope.text (fixedAfter scope.text a.joined.scan.position
    "end" true) "if" true) ";" false = _
  rw [original, last, src.token (i := 45) (w := "end") (word := true) rfl (by decide),
    src.token (i := 46) (w := "if") (word := true) rfl (by decide)]
  exact src.token (i := 47) (w := ";") (word := false) rfl (by decide)

open ScalarFunctions.Initializers in
theorem scanEnd {file : OriginalFile} {k rows f bounds ctx} (src : Script k rows file.prefixBytes)
    (mark : (marks 0 rows)[24]? = some f) (body : BodyContext f bounds ctx)
    {scan : BodyScan} (entry : scan.position = cursor rows 32) (catalog procedures)
    (ok : (ClosedPhysical.procedureBodyScan file true file.prefixBytes ctx scan .endOnly catalog
      procedures).scan.position ≠ 0) :
    (ClosedPhysical.procedureBodyScan file true file.prefixBytes ctx scan .endOnly catalog
      procedures).scan.position = cursor rows 48 := by
  unfold ClosedPhysical.procedureBodyScan at ok ⊢
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl] at ok ⊢
  let p := ClosedPhysical.machine file ctx (fun c => CatalogDeclarations.lookup c ctx.arrayTypes)
  let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, ctx, catalog, procedures⟩
  have native : BodyContext f bounds (p.native scope).model := ⟨body.scalars, body.texts, body.mask⟩
  have ends : atBodyStop scope.text (cursor rows 48) .endOnly = true := by
    change decide (fixedAfter file.prefixBytes (cursor rows 48) "end" true ≠ 0) = true
    rw [src.token (i := 48) (w := "end") (word := true) rfl (by decide)]
    exact decide_eq_true (Nat.succ_ne_zero _)
  exact readStopped p scope (applicationOf scan) .endOnly
    (ifStatement src mark p scope rfl body native _ entry) ends ok

end Silver.Dispatch713
