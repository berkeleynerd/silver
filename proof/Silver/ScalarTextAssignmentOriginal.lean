module

public import Silver.ScalarTextAssignmentReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment
open Compose Initializers Predicate ApplicationPackages PackageBindings ScalarReadEffects
open OutputStatement NativeText

set_option maxRecDepth 4096

attribute [local irreducible] reachedSource checkAt

private theorem char_result {text : Source} {read : Nat → Atom} {before : ApplicationScan} {target targetAfter mask}
    (ok : (Native.finish text before (Native.charArm text read before target targetAfter mask)).scan.position ≠ 0) :
    let a := read (fixedAfter text targetAfter ":=" false)
    a.after ≠ 0 ∧ Native.finish text before (Native.charArm text read before target targetAfter mask) =
      Basic.finish text before (Native.written before target a.after (stateUnion mask a.reads.stateReads)) := by
  by_cases zero : (read (fixedAfter text targetAfter ":=" false)).after = 0
  · exact False.elim (ok (by simp only [Native.charArm, zero, ↓reduceIte, Native.finish]; rfl))
  · exact ⟨zero, by simp only [Native.charArm, zero, ↓reduceIte, Native.finish]⟩

theorem character_original {file} {s : Site file} (ready : s.Ready)
    (chosen : basicKind file.prefixBytes s.ctx s.before.scan = .assignment)
    (impure : s.ctx.pure = false) {name : ResolvedTextName file.prefixBytes s.ctx s.before.scan.position} (mutable : name.info.mutable = true)
    {form : Form} (address : AddressAt s name form) (typed : form.kind = .character) (matching : form.matches name.info = true)
    (checks : ∃ extra, form.check s.ctx s.static s.flow name.info oneCharacter = some extra)
    {targetAfter : Nat} (position : fixedAfter file.prefixBytes targetAfter ":=" false = form.valueStart file.prefixBytes name.after)
    (low : file.first ≤ targetAfter) (high : targetAfter ≤ file.prefixBytes.length + 1)
    (ok : (Native.finish file.prefixBytes s.before (Native.charArm file.prefixBytes s.read.character s.before name.target targetAfter
      (form.priorReads s.origin s.before.reads))).scan.position ≠ 0) :
    ∃ payload, At s payload (Native.finish file.prefixBytes s.before
      (Native.charArm file.prefixBytes s.read.character s.before name.target targetAfter (form.priorReads s.origin s.before.reads))) := by
  obtain ⟨positive, result⟩ := char_result ok
  obtain ⟨v, start, bounded, value, size⟩ := character_read ready low high positive
  let p : Payload := ⟨name.target, form, v⟩
  have inferred : p.infer s.ctx s.static s.flow = some oneCharacter := size
  obtain ⟨extra, accepted⟩ := checks
  have checked : p.check s.ctx s.static s.flow = some (p.valueObligations s.ctx s.static s.flow ++ extra) := by
    simp only [Payload.check, show p.target = name.target from rfl, show p.form = form from rfl, name.source.typed,
      Bind.bind, Option.bind, impure, mutable, matching, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      inferred, accepted]
    rfl
  rw [result] at ok ⊢
  obtain ⟨finish, progress⟩ := complete_finish (s := s) (p := p) value.cursor
    (congrArg (fun r : ReadEffect => stateUnion (form.priorReads s.origin s.before.reads) r.stateReads) value.mask) ok
  rw [finish]
  refine ⟨p, .step name form v chosen mutable address (position ▸ start) (position ▸ bounded) ?_ ⟨_, checked⟩ progress⟩
  rw [typed, ← position]
  exact value.source

noncomputable def Site.branchResult {file} (s : Site file) (b : Native.Branch)
    (name : ResolvedTextName file.prefixBytes s.ctx s.before.scan.position) : ApplicationScan :=
  Native.finish file.prefixBytes s.before
    (b.run file.prefixBytes s.before name.info ⟨name.after, name.target⟩ s.read)

theorem whole_original {file} {s : Site file} (ready : s.Ready)
    (chosen : basicKind file.prefixBytes s.ctx s.before.scan = .assignment)
    (impure : s.ctx.pure = false) {name : ResolvedTextName file.prefixBytes s.ctx s.before.scan.position} (mutable : name.info.mutable = true)
    (string : name.info.isCharacter = false) (plain : fixedAfter file.prefixBytes name.after "(" false = 0)
    (ok : (s.branchResult .whole name).scan.position ≠ 0) :
    ∃ p, At s p (s.branchResult .whole name) := by
  let p := fixedAfter file.prefixBytes name.after ":=" false
  let raw := s.read.string p
  let length := summaryOf raw.toExpressionResult
  let before := s.before
  let mask := stateUnion before.reads raw.reads.stateReads
  have eqn : s.branchResult .whole name =
      if raw.after = 0 ∨ fitsLengthSummary before.scan.facts.path length = false ∨
          equalLengthIntervals before.scan.facts.path length (BasicNative.bindingSummary name.info) = false
      then Basic.invalid before else Basic.finish file.prefixBytes before (Native.written before name.target raw.after mask) := by
    unfold Site.branchResult Native.Branch.run
    dsimp only
    split <;> rfl
  rw [eqn] at ok ⊢
  split at ok
  · exact False.elim (ok rfl)
  rename_i guards
  rw [ite_eq_right guards]
  have positive : raw.after ≠ 0 := fun h => guards (Or.inl h)
  have cap : fitsLengthSummary s.flow.path length = true := by
    cases e : fitsLengthSummary s.flow.path length with
    | true => rfl
    | false => exact False.elim (guards (Or.inr (Or.inl e)))
  have same : equalLengthSummary s.flow.path length name.info.bound.summary = true := by
    have vals := equalLengthIntervals_exact s.flow.path length name.info.bound.summary
    cases e : equalLengthSummary s.flow.path length name.info.bound.summary with
    | true => rfl
    | false => exact False.elim (guards (Or.inr (Or.inr (vals.trans e))))
  have present : p ≠ 0 := by
    intro zero
    apply positive
    change (ValueAtom.readInFlow file s.ctx s.catalog NativeInput.ordinary s.before.scan.facts
      (fun f => s.ctx.flow f) s.static s.lengths p).after = 0
    unfold ValueAtom.readInFlow NativeText.expression
    rw [NativeText.tail, ite_eq_left zero]
    rfl
  have extent := name.source.extent ready.bounded
  have span := assignment_token extent.2 present
  have start : file.first ≤ p := Nat.le_trans ready.start (Nat.le_of_lt (Nat.lt_trans extent.1 span.1))
  obtain ⟨v, original⟩ := operandAt_readInFlow (catalog := s.catalog) .put ready.context ready.compatible ready.path
    start span.2 positive
  have source := original.original span.2
  let payload : Payload := ⟨name.target, .whole, v⟩
  have read : payload.infer s.ctx s.static s.flow = some length := source.2
  have checked : ∃ checks, payload.check s.ctx s.static s.flow = some checks := by
    simp only [Payload.check, show payload.target = name.target from rfl, show payload.form = .whole from rfl, name.source.typed,
      Bind.bind, Option.bind, impure, mutable, Form.matches, string, Bool.not_false, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, read, Form.check, cap, same, Bool.true_and]
    exact ⟨_, rfl⟩
  obtain ⟨finalEq, progress⟩ := complete_finish (s := s) (p := payload) original.cursor
    (congrArg (fun r : ReadEffect => stateUnion before.reads r.stateReads) original.mask) ok
  exact ⟨payload, finalEq ▸ At.step name .whole v chosen mutable (.whole string plain) start span.2 source.1 checked progress⟩

private theorem element_original {file} {s : Site file} (ready : s.Ready)
    (chosen : basicKind file.prefixBytes s.ctx s.before.scan = .assignment)
    (impure : s.ctx.pure = false) {name : ResolvedTextName file.prefixBytes s.ctx s.before.scan.position}
    (found : resolveTextName file.prefixBytes s.ctx s.before.scan.position = some name) (mutable : name.info.mutable = true)
    (ok : (s.branchResult .element name).scan.position ≠ 0) : ∃ p, At s p (s.branchResult .element name) := by
  let element := s.read.element s.before.scan.position
  let mask := stateUnion s.before.reads element.reads.stateReads
  change (Native.finish _ s.before (Native.charArm _ s.read.character s.before name.target element.after mask)).scan.position ≠ 0 at ok
  change ∃ p, At s p (Native.finish _ s.before (Native.charArm _ s.read.character s.before name.target element.after mask))
  obtain ⟨positive, _⟩ := char_result ok
  have present : element.after ≠ 0 := fixedAfter_nonzero (Native.char_positive positive)
  obtain ⟨originalName, c, lo, stop, index⟩ := element_target s.origin s.grammar s.static s.flow s.before.scan.position ready.bounded present
  have nameEq : originalName = name := Option.some.inj (index.head.found.symm.trans found)
  subst originalName
  have after : element.after = stop := congrArg (fun a : Atom => a.after) index.native
  have reads : element.reads = ReadEffects.complete s.origin (.integer c.term) c.parsed.value.entries :=
    (congrArg (fun a : Atom => a.reads) index.native).trans index.index.mask
  have accumulated : mask = (Form.element c).priorReads s.origin s.before.reads :=
    congrArg (fun r : ReadEffect => stateUnion s.before.reads r.stateReads) reads
  rw [accumulated] at ok ⊢
  have close := ImageAtom.fixed_of_symbol (word := ")") (by decide) (by decide) index.closing
  have position : fixedAfter file.prefixBytes element.after ":=" false = (Form.element c).valueStart file.prefixBytes name.after := by
    simp only [Form.valueStart, close, after]
  have named := name.source.extent ready.bounded
  have opened := symbol_extent named.2 index.head.openAt
  have inside : c.start ≤ file.prefixBytes.length + 1 := index.start ▸ opened.2
  have operand := s.grammar.bounds inside index.index.source
  have closed := symbol_extent operand.2 index.closing
  have first : file.first ≤ c.start := by rw [index.start]; exact Nat.le_trans ready.start (Nat.le_of_lt (Nat.lt_trans named.1 opened.1))
  have start : file.first ≤ element.after := after ▸ Nat.le_trans first (Nat.le_of_lt (Nat.lt_trans operand.1 closed.1))
  have finish : element.after ≤ file.prefixBytes.length + 1 := after ▸ closed.2
  apply character_original ready chosen impure mutable (.element index) rfl _ _ position start finish ok
  · simp [Form.matches, index.head.string, index.head.fixed]
  · have evaluated : c.term.infer (checkAt (expressionActualOps (callerAt s.ctx)) c.parsed.value.entries s.static) s.flow = some lo.bounds :=
      index.index.inferred
    simp only [Form.check, evaluated, Bind.bind, Option.bind, index.bounds, and_self, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- A positive result from the text arm of Basic_Body recovers its original
writable target and which of the three right-side readers was reached. -/
theorem of_arm {file} (ctx : Predicate.Native.Context) {catalog static lengths before}
    (ready : (Site.mk ctx.model before catalog static lengths : Site file).Ready)
    (chosen : basicKind file.prefixBytes ctx.model before.scan = .assignment)
    (accepted : (Native.finish file.prefixBytes before (Native.arm file.prefixBytes ctx before
      (Site.mk ctx.model before catalog static lengths : Site file).read)).scan.position ≠ 0) :
    let s : Site file := ⟨ctx.model, before, catalog, static, lengths⟩
    ∃ p, At s p (Native.finish file.prefixBytes before (Native.arm file.prefixBytes ctx before s.read)) := by
  let s : Site file := ⟨ctx.model, before, catalog, static, lengths⟩
  change ∃ p, At s p (Native.finish file.prefixBytes before (Native.arm file.prefixBytes ctx before s.read))
  change (Native.finish file.prefixBytes before (Native.arm file.prefixBytes ctx before s.read)).scan.position ≠ 0 at accepted
  unfold Native.arm at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  rename_i impure
  rw [ite_eq_right impure]
  have pureFlag : s.ctx.pure = false := Bool.eq_false_iff.mpr impure
  rw [ScalarBodyNative.stringTargetEval_model] at accepted ⊢
  let target := stringAssignmentTarget file.prefixBytes s.ctx before.scan
  let row := (ctx.names.get target.target).getD {}
  change (Native.finish _ before (if target.target = 0 then _ else
    (Native.branch _ row target.position).run _ before row ⟨target.position, target.target⟩ s.read)).scan.position ≠ 0 at accepted
  change ∃ p, At s p (Native.finish _ before (if target.target = 0 then _ else
    (Native.branch _ row target.position).run _ before row ⟨target.position, target.target⟩ s.read))
  split at accepted
  · exact False.elim (accepted rfl)
  rename_i present
  rw [ite_eq_right present]
  obtain ⟨name, found, slot, ending, mutable⟩ := Native.writable_target present
  have info : row = name.info := by
    change (s.ctx.names.get target.target).getD {} = name.info
    rw [← slot, name.source.typed]
    rfl
  rw [info, ← slot, ← ending] at accepted ⊢
  change (s.branchResult (Native.branch _ name.info name.after) name).scan.position ≠ 0 at accepted
  change ∃ p, At s p (s.branchResult (Native.branch _ name.info name.after) name)
  unfold Native.branch at accepted ⊢
  split at accepted
  · rename_i character
    rw [ite_eq_left character]
    have span := name.source.extent ready.bounded
    exact character_original ready chosen pureFlag mutable (.character character) rfl character ⟨[], by simp [Form.check]⟩
      rfl (Nat.le_trans ready.start (Nat.le_of_lt span.1)) span.2 accepted
  rename_i ordinary
  rw [ite_eq_right ordinary]
  split at accepted
  · rename_i index
    rw [ite_eq_left index]
    exact element_original ready chosen pureFlag found mutable accepted
  rename_i whole
  rw [ite_eq_right whole]
  exact whole_original ready chosen pureFlag mutable (Bool.eq_false_iff.mpr ordinary) (Classical.not_not.mp whole) accepted

end Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment
