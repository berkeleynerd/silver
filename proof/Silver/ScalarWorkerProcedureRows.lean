module

public import Silver.ScalarWorkerStatementCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Procedure
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ApplicationPackages PackageBindings ProcedureCallNative

attribute [local irreducible] NativeInput.callsAt reachedSource

variable {file : OriginalFile}

/-- The native frame supplies the ordinary input and each watch produced by
a writable argument. The installed row keeps its own original payload cursor. -/
structure Calls (lib : PhysicalLibrary) (s : BasicStatement.Site file) : Prop where
  ordinary : (statementFrame s NativeInput.ordinary).Agreement lib
  replay : ∀ p f, (statementFrame s {NativeInput.ordinary with
    watch := (payloadBody.eval s.procedure (originalRead s.sources) p f).object}).Agreement lib

private abbrev actual (lib : PhysicalLibrary) (s : BasicStatement.Site file) :=
  procedure lib.toPhysicalWorkers file s.ctx

private noncomputable abbrev original (s : BasicStatement.Site file) := originalRead s.sources

variable (lib : PhysicalLibrary) (s : BasicStatement.Site file)
    (model : s.sources.model [] s.ctx.model = s.ctx.model.flow) (reads : Calls lib s)

include model in
private theorem input_equal (policy : NativeInput.Policy) (agreement : (statementFrame s policy).Agreement lib)
    (p : Nat) (f : ProcedureBindings.Formal) (atP : Position file p) :
    s.procedure.input (actual lib s) p f policy = s.procedure.input (original s) p f policy := by
  change _ = NativeInput.implementation.eval
    (NativeInput.callsAt file s.ctx.model s.catalog policy s.before.scan.facts
      (s.sources.model [] s.ctx.model) (s.sources.bodies s.catalog) (s.sources.lengths [] s.ctx.model)) _ p
  rw [model]
  exact (agreement.atPosition atP).2.2 _

include model reads in
private theorem payload_equal {p f} (atP : Position file p) :
    payloadBody.eval s.procedure (actual lib s) p f = payloadBody.eval s.procedure (original s) p f := by
  unfold PayloadBody.eval
  split
  · simp only [payloadBody, PayloadArm.eval, input_equal lib s model NativeInput.ordinary reads.ordinary p f atP]
  · rfl

private def RowDomain (s : BasicStatement.Site file) (a : ProcedureCallNative.Actual) : Prop :=
  Position file a.first ∧ (a.object = none ∨ ∃ p f, a.object = (payloadBody.eval s.procedure (original s) p f).object)

private theorem payload_domain {p f} (atP : Position file p) :
    RowDomain s (payloadBody.eval s.procedure (original s) p f) := by
  refine ⟨?_, Or.inr ⟨p, f, rfl⟩⟩
  unfold PayloadBody.eval
  split <;> dsimp only [payloadBody, PayloadArm.eval] <;> split <;> first | exact Or.inl rfl | exact atP

include model reads in
private theorem entry_equal (id : Identity) (after first last : Nat) (before : ProcedureCallNative.Frame) (ordinal : Nat)
    (start : file.first ≤ before.cursor) (limit : before.cursor ≤ file.prefixBytes.length + 1)
    (window : first ≤ ordinal ∧ ordinal ≤ last) :
    s.procedure.entry (actual lib s) id after first last before ordinal =
      s.procedure.entry (original s) id after first last before ordinal := by
  unfold Site.entry
  dsimp only
  split
  · rfl
  · rename_i good
    obtain ⟨later, bound⟩ := selection_span (text := s.procedure.text) (catalog := s.procedure.catalog) (locals := s.procedure.locals)
      (id := id) (named := before.named) limit window (not_or.mp good).1
    rw [payload_equal lib s model reads (Or.inr ⟨Nat.le_trans start later, bound⟩)]

private def Domain (s : BasicStatement.Site file) (before : ProcedureCallNative.Frame) : Prop :=
  file.first ≤ before.cursor ∧ before.cursor ≤ file.prefixBytes.length + 1 ∧ ∀ i, RowDomain s (before.rows i)

private theorem install {id after first last before ordinal r}
    (entry : s.procedure.entry (original s) id after first last before ordinal = some r)
    (domain : Domain s before) (window : first ≤ ordinal ∧ ordinal ≤ last) : Domain s (before.install r) := by
  have row := entry_original entry
  have trace : RowsAt s.procedure (original s) id after first last before [ordinal] [r] (before.install r) :=
    .next row (.done _)
  have located := (trace.reached s.sources rfl domain.1 domain.2.1
    (by intro i h; obtain rfl := List.mem_singleton.mp h; exact window) r List.mem_cons_self).1
  let word := if r.ordinal = last then ")" else ","
  have nonempty : 0 < word.toList.length := by dsimp only [word]; split <;> decide
  have next : Position file r.next := by
    rw [row.punctuation]
    exact (Position.token (file := file) (p := r.actual.after)
      (Or.inr ⟨Nat.le_trans located.start (Nat.le_of_lt located.later), located.stop⟩) word false nonempty)
  obtain failed | ⟨moved, bounded⟩ := next
  · exact False.elim (row.nextPresent failed)
  · refine ⟨moved, bounded, fun i => ?_⟩
    by_cases hit : i = r.selection.formal
    · change RowDomain s (if i = _ then _ else _)
      rw [ite_eq_left hit, row.payload]
      exact payload_domain s (Or.inr ⟨located.start, located.bounded⟩)
    · change RowDomain s (if i = _ then _ else _)
      rw [ite_eq_right hit]
      exact domain.2.2 i

include model reads in
private theorem parse (id : Identity) (after first last : Nat) (order : List Nat) (before : ProcedureCallNative.Frame)
    (domain : Domain s before) (window : ∀ i ∈ order, first ≤ i ∧ i ≤ last) :
    s.procedure.parseRows (actual lib s) id after first last before order =
      s.procedure.parseRows (original s) id after first last before order ∧
    ∀ finish, s.procedure.parseRows (original s) id after first last before order = some finish → Domain s finish := by
  induction order generalizing before with
  | nil => exact ⟨rfl, fun _ found => Option.some.inj found ▸ domain⟩
  | cons ordinal more ih =>
    have thisWindow := window ordinal List.mem_cons_self
    simp only [Site.parseRows, entry_equal lib s model reads id after first last before ordinal domain.1 domain.2.1 thisWindow]
    cases found : s.procedure.entry (original s) id after first last before ordinal with
    | none => exact ⟨rfl, fun _ impossible => by contradiction⟩
    | some r =>
      dsimp only [bind, Option.bind_some]
      exact ih (before.install r) (install s found domain thisWindow) (fun i h => window i (List.mem_cons_of_mem _ h))

include model reads in
private theorem sibling {w a} (writable : RowDomain s w) (sibling : RowDomain s a) (f : ProcedureBindings.Formal) :
    siblingBody.eval s.procedure (actual lib s) w a f = siblingBody.eval s.procedure (original s) w a f := by
  unfold SiblingBody.eval
  split
  · rfl
  split
  · rfl
  have agreement : (statementFrame s {NativeInput.ordinary with watch := w.object}).Agreement lib := by
    rcases writable.2 with absent | ⟨p, formal, installed⟩
    · simpa only [absent, NativeInput.ordinary] using reads.ordinary
    · rw [installed]
      exact reads.replay p formal
  simp only [siblingBody, SiblingArm.eval, input_equal lib s model _ agreement a.first f sibling.1]

include model reads in
private theorem check (id : Identity) (after : Nat) (allSlots : List Nat) (rows : Nat → ProcedureCallNative.Actual)
    (domain : ∀ i, RowDomain s (rows i)) (scan : ApplicationScan) (order : List Nat) :
    s.procedure.checkRows (actual lib s) id after allSlots rows scan order =
      s.procedure.checkRows (original s) id after allSlots rows scan order := by
  have conflicts (i : Nat) : siblingConflict s.procedure (actual lib s) id after rows i =
      siblingConflict s.procedure (original s) id after rows i := by
    funext j
    unfold siblingConflict
    rw [sibling lib s model reads (domain i) (domain j)]
  induction order generalizing scan with
  | nil => rfl
  | cons i more ih =>
    have checked : s.procedure.checkRow (actual lib s) id after allSlots rows scan i =
        s.procedure.checkRow (original s) id after allSlots rows scan i := by
      unfold Site.checkRow
      rw [conflicts]
    simp only [Site.checkRows, checked]
    cases result : s.procedure.checkRow (original s) id after allSlots rows scan i with
    | none => rfl
    | some next => exact ih next

include model reads in
private theorem run_equal (id : Identity) (after : Nat)
    (first : file.first ≤ after) (limit : after ≤ file.prefixBytes.length + 1) :
    let c : ProcedureCallNative.Invocation := ⟨s.procedure, id, after⟩
    run c (actual lib s) = run c (original s) := by
  let c : ProcedureCallNative.Invocation := ⟨s.procedure, id, after⟩
  change run c (actual lib s) = run c (original s)
  unfold run CallBody.eval
  cases entered : c.opening with
  | none => rfl
  | some input =>
    have opened := (opening_source entered).2.2
    have valid : Domain s input := by
      cases opened with
      | bare => exact ⟨first, limit, fun _ => ⟨Or.inl rfl, Or.inl rfl⟩⟩
      | actuals _ _ _ _ present =>
        have p := (Position.token (file := file) (p := after) (Or.inr ⟨first, limit⟩) "(" false (by decide)).resolve_left present
        exact ⟨p.1, p.2, fun _ => ⟨Or.inl rfl, Or.inl rfl⟩⟩
    obtain ⟨parsed, validRows⟩ := parse lib s model reads id after c.item.formalFirst c.lastSlot c.slots input valid
      (fun i member => ⟨(opened.window member).2.1, (opened.window member).2.2.1⟩)
    simp only [callBody, Loop.eval, bind, Option.bind_some, pure]
    rw [parsed]
    cases found : s.procedure.parseRows (original s) id after c.item.formalFirst c.lastSlot input c.slots with
    | none => rfl
    | some rows =>
      simp only [Option.bind_some]
      rw [check lib s model reads id after c.slots rows.rows (validRows rows found).2.2 rows.result c.slots]

include model reads in
/-- Resolving a procedure keeps its early return even when an actual, a
sibling check or the trailing delimiter fails. An unresolved call returns
none, leaving the same cursor available to the String assignment arm. -/
theorem attempt_equal (first : file.first ≤ s.before.scan.position)
    (bound : s.before.scan.position ≤ file.prefixBytes.length + 1) :
    attempt s.procedure (procedure lib.toPhysicalWorkers file s.ctx) = s.attempt := by
  unfold BasicStatement.Site.attempt attempt
  split
  · cases selected : resolver.eval s.procedure.text s.procedure.ctx s.procedure.catalog
        s.procedure.locals s.procedure.before.scan.position with
    | none => simp only [Option.map_none]
    | some head =>
      obtain ⟨id, after⟩ := head
      obtain ⟨ref, _, source, visible, _, endEq⟩ := (resolve_iff bound).mp selected
      have same := QualifiedNames.read_complete source
      have positive : (QualifiedNames.read s.procedure.text.bytes s.procedure.before.scan.position).after ≠ 0 := same ▸ visible.1
      have extent := (QualifiedNames.read_success s.procedure.text.bytes s.procedure.before.scan.position bound positive).2.2
      rw [same, endEq] at extent
      simp only [Option.map_some]
      exact congrArg (fun result => some (Basic.finish s.procedure.text.bytes s.procedure.before result))
        (run_equal lib s model reads id after (Nat.le_trans first (Nat.le_of_lt extent.1)) extent.2)
  · rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Procedure
