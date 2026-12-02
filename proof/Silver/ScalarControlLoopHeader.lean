module

public import Silver.ScalarControlCountedHeader
public import Silver.PredicateBodyMeaning

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
open Compose Predicate ApplicationPackages PackageBindings

inductive Scanner | ordinary | application

structure Site (file : OriginalFile) where
  ctx : ParseContext
  catalog : Visibility.Catalog
  before : ApplicationScan
  bodies : Bodies
  lengths : ConditionGrammar file.prefixBytes

def Site.binder {file} (s : Site file) : NameSpan :=
  ⟨loopFirst file.prefixBytes s.before.scan, loopNameAfter file.prefixBytes s.before.scan⟩

def Site.allowed {file} (s : Site file) (scanner : Scanner) : Bool :=
  let name := s.binder
  let spells := fun (word : String) => Named.nameIs file.prefixBytes name.first name.after (word.toList.map Char.toNat)
  let packageClash := match scanner with
    | .ordinary => decide (s.ctx.packageFirst ≠ 0) &&
        Named.equalName file.prefixBytes s.ctx.packageFirst s.ctx.packageAfter name.first name.after
    | .application => sameName file.text name ⟨s.catalog.library.nameFirst, s.catalog.library.nameAfter⟩
  decide (name.first ≠ 0 ∧ name.first < name.after) &&
    (!Named.forbiddenName file.prefixBytes name.first name.after || spells "string") &&
    !(s.ctx.hasArguments && spells "silver_arguments") && !packageClash &&
    decide (s.ctx.scalarNames.length ≠ ScalarExpression.maxBindings)

def Site.positioned {file} (s : Site file) (p : Nat) : ApplicationScan :=
  {s.before with scan := {s.before.scan with position := p}}

def Site.iterable {file} (s : Site file) : ArrayBindings.Binding :=
  ArrayBindings.binding s.ctx.arrayNames (loopArrayTarget file.prefixBytes s.ctx s.before.scan)

noncomputable def Site.pair {file} (s : Site file) : Counted.Bounds :=
  Counted.readBounds file s.ctx s.catalog s.binder s.before.scan.facts s.bodies s.lengths
    (loopLowerPosition file.prefixBytes s.before.scan)

structure Result where
  input : ApplicationScan
  bounds : Integer.Interval
  definite : Bool

def Site.arrayResult {file} (s : Site file) : Result :=
  let first := skipAt file.prefixBytes (loopLowerPosition file.prefixBytes s.before.scan)
  let last := nameAfter file.prefixBytes first
  ⟨s.positioned (fixedAfter file.prefixBytes last "loop" true), s.iterable.componentBounds, true⟩

def Site.rangeResult {file} (s : Site file) : Result :=
  let shape := loopRange file.prefixBytes s.ctx s.before.scan
  ⟨s.positioned (fixedAfter file.prefixBytes shape.after "loop" true), shape.bounds, true⟩

noncomputable def Site.countedResult {file} (s : Site file) : Result :=
  let pair := s.pair
  ⟨pair.input file.prefixBytes s.before, Integer.loopBounds pair.low.bounds pair.high.bounds,
    Integer.loopDefinite pair.low.bounds pair.high.bounds⟩

def finish (before : ApplicationScan) (result : Result) : Option Result :=
  if before.scan.position < result.input.scan.position then some result else none

noncomputable def read {file} (scanner : Scanner) (s : Site file) : Option Result :=
  if !s.allowed scanner then none
  else if loopIsArray file.prefixBytes s.before.scan then
    if loopArrayAllowed file.prefixBytes s.ctx s.before.scan then finish s.before s.arrayResult else none
  else if (loopRange file.prefixBytes s.ctx s.before.scan).after ≠ 0 then finish s.before s.rangeResult
  else finish s.before s.countedResult

/-- An OF loop retains the selected binding. A Range loop retains the
actual apostrophe, array/type lookup and Range designator. -/
inductive Selected {file} (s : Site file) : Loops.Header → Result → Prop
  | array (form : loopIsArray file.prefixBytes s.before.scan = true)
      (admitted : loopArrayAllowed file.prefixBytes s.ctx s.before.scan = true) :
      Selected s (.array (loopReverse file.prefixBytes s.before.scan) s.iterable.viewDescriptor) s.arrayResult
  | range {parsed : ScalarExpression.ArrayAttributes.ParsedQuery}
      (form : loopIsArray file.prefixBytes s.before.scan = false)
      (present : (loopRange file.prefixBytes s.ctx s.before.scan).after ≠ 0)
      (original : ScalarExpression.ArrayAttributes.At file.prefixBytes s.ctx.scalarNames s.ctx.arrayTable
        (loopLowerPosition file.prefixBytes s.before.scan) s.binder.first s.binder.after true parsed) :
      Selected s (.range (loopReverse file.prefixBytes s.before.scan) parsed.shape) s.rangeResult
  | counted {r : Counted.Reading} (form : loopIsArray file.prefixBytes s.before.scan = false)
      (noRange : (loopRange file.prefixBytes s.ctx s.before.scan).after = 0)
      (original : r.At file s.ctx s.catalog s.binder s.before.scan.facts s.bodies s.lengths
        (loopLowerPosition file.prefixBytes s.before.scan) s.pair) :
      Selected s (r.header (loopReverse file.prefixBytes s.before.scan)) s.countedResult

private theorem finish_success {before result out} (found : finish before result = some out) :
    before.scan.position < result.input.scan.position ∧ result = out := by
  unfold finish at found
  split at found
  · exact ⟨by assumption, Option.some.inj found⟩
  · contradiction

theorem counted_start {text : Source} {scan : BodyScan} (form : loopIsArray text scan = false)
    (bounded : scan.position ≤ text.length + 1) (present : loopLowerPosition text scan ≠ 0) :
    scan.position < loopLowerPosition text scan := by
  let start := fixedAfter text (loopNameAfter text scan) "in" true
  have cursor : loopInAfter text scan = start := by simp [loopInAfter, form, start]
  have follows : start ≠ 0 ∧ start ≤ loopLowerPosition text scan := by
    cases rev : loopReverse text scan with
    | false =>
      have same : loopLowerPosition text scan = start := by simp [loopLowerPosition, rev, cursor]
      exact ⟨same ▸ present, Nat.le_of_eq same.symm⟩
    | true =>
      have same : loopLowerPosition text scan = fixedAfter text start "reverse" true := by simp [loopLowerPosition, rev, cursor]
      rw [same] at present ⊢
      exact ⟨fixedAfter_nonzero present, Nat.le_of_lt (Expressions.model_fixed_advances _ _ _ _
        (fixedAfter_result_bound _ _ "in" true (by decide)) (by decide) present)⟩
  have named := Expressions.model_name_advances text (loopFirst text scan) (fixedAfter_nonzero follows.1)
  have keyword : fixedAfter text scan.position "for" true ≠ 0 := by
    intro zero
    simpa [loopFirst, zero, skipAt] using named.1
  have first := skipAt_advances _ _ (fixedAfter_result_bound text _ "for" true (by decide)) (Nat.ne_of_gt named.1)
  have afterIn := Expressions.model_fixed_advances text (loopNameAfter text scan) "in" true
    (Expressions.model_name_valid _ _) (by decide) follows.1
  exact Nat.lt_of_lt_of_le (Nat.lt_trans (Expressions.model_fixed_advances _ _ _ _ bounded (by decide) keyword)
    (Nat.lt_of_le_of_lt first (Nat.lt_trans named.2 afterIn))) follows.2

attribute [local irreducible] Counted.read Counted.readBounds reachedSource ScalarExpression.ArrayAttributes.read
  loopIsArray loopArrayAllowed loopFirst loopNameAfter loopRange

theorem read_selected {file : OriginalFile} {scanner} {s : Site file} {out : Result}
    (readers : (reachedSource file s.ctx s.catalog s.binder (fun f => s.ctx.flow f) s.bodies s.lengths).Valid
      s.ctx (fun f => s.ctx.flow f) s.bodies)
    (compatible : ScalarMetadata.OverlayCompatible s.ctx.scalarNames s.ctx.declarationCount s.before.scan.facts)
    (within : s.before.scan.facts.path.Bounded) (started : file.first ≤ s.before.scan.position)
    (bounded : s.before.scan.position ≤ file.prefixBytes.length + 1) (found : read scanner s = some out) :
    s.allowed scanner = true ∧ s.before.scan.position < out.input.scan.position ∧ ∃ h, Selected s h out := by
  unfold read at found
  split at found
  · contradiction
  · rename_i permitted
    refine ⟨Bool.eq_true_of_ne_false (by simpa only [Bool.not_eq_true'] using permitted), ?_⟩
    split at found
    · rename_i array
      split at found
      · rename_i allowed
        obtain ⟨advance, same⟩ := finish_success (before := s.before) (result := s.arrayResult) found
        subst out
        exact ⟨advance, _, Selected.array (s := s) array allowed⟩
      · contradiction
    · rename_i form
      have counted := Bool.eq_false_iff.mpr form
      split at found
      · rename_i range
        obtain ⟨advance, same⟩ := finish_success (before := s.before) (result := s.rangeResult) found
        subst out
        have present := range
        unfold loopRange ScalarExpression.ArrayAttributes.read at range
        split at range
        · exact False.elim (range rfl)
        · rename_i parsed entered
          exact ⟨advance, _, Selected.range (s := s) counted present (ScalarExpression.ArrayAttributes.at_iff.mpr entered)⟩
      · rename_i noRange
        obtain ⟨advance, same⟩ := finish_success (before := s.before) (result := s.countedResult) found
        subst out
        have opening : s.pair.opening file.prefixBytes ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance)
        have lower : loopLowerPosition file.prefixBytes s.before.scan ≠ 0 := by
          intro zero
          apply opening
          simp only [Site.pair, Counted.readBounds, Counted.Bounds.opening, zero, Counted.read_zero]
          change fixedAfter file.prefixBytes
            (Counted.read file s.ctx s.catalog s.binder none s.before.scan.facts s.bodies s.lengths 0).after "loop" true = 0
          rw [Counted.read_zero]
          rfl
        have beginAt := Nat.le_trans started (Nat.le_of_lt (counted_start counted bounded lower))
        obtain ⟨r, source⟩ := Counted.readBounds_original readers compatible within beginAt
          (loopLowerPosition_bound _ _) opening
        exact ⟨advance, _, .counted counted (Classical.not_not.mp noRange) source⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
