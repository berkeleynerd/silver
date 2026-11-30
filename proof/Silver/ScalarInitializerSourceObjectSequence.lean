module

public import Silver.ScalarInitializerSourceObjectDispatch

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

structure StoredBlock where
  control : Compose.ParserState
  facts : Facts
  rows : List Declaration

def StoredBlock.withHead (tail : StoredBlock) (d : Declaration) : StoredBlock :=
  {tail with rows := d :: tail.rows}

/-- The source sequence stops immediately before the written begin. This is the
entire Function_Locals loop for a closed routine. In Main it covers a suffix
of object declarations after the other declaration alternatives are exhausted. -/
inductive StoredObjectsAt (region : StoredRegion) (file : OriginalFile) (arguments : Bool)
    (ctx : EntryContext) (s : Scope) (readers : Compose.ParserState → Facts → StoredReaders file) :
    Compose.ParserState → Facts → StoredBlock → Prop
  | done {state before} : state.position ≠ 0 → Compose.fixedAfter file.prefixBytes state.position "begin" true ≠ 0 →
      StoredObjectsAt region file arguments ctx s readers state before ⟨state, before, []⟩
  | step {state before selected tail} : state.position ≠ 0 → Compose.fixedAfter file.prefixBytes state.position "begin" true = 0 →
      readStoredObject region file arguments state before ctx s (readers state before) = some selected →
      Predicate.remainingAt file.prefixBytes (selected.val.control file state (s.caller ctx before)).position <
        Predicate.remainingAt file.prefixBytes state.position →
      StoredObjectsAt region file arguments ctx s readers (selected.val.control file state (s.caller ctx before))
        (selected.val.after file state s ctx before) tail →
      StoredObjectsAt region file arguments ctx s readers state before (tail.withHead (selected.val.row file state s))

def readStoredObjects (region : StoredRegion) (file : OriginalFile) (arguments : Bool) (ctx : EntryContext)
    (s : Scope) (readers : Compose.ParserState → Facts → StoredReaders file) (state : Compose.ParserState) (before : Facts) :
    Option StoredBlock :=
  if state.position = 0 then none
  else if Compose.fixedAfter file.prefixBytes state.position "begin" true ≠ 0 then some ⟨state, before, []⟩
  else match readStoredObject region file arguments state before ctx s (readers state before) with
    | none => none
    | some selected =>
      let next := selected.val.control file state (s.caller ctx before)
      if _advanced : Predicate.remainingAt file.prefixBytes next.position < Predicate.remainingAt file.prefixBytes state.position then
        (readStoredObjects region file arguments ctx s readers next (selected.val.after file state s ctx before)).map
          fun tail => tail.withHead (selected.val.row file state s)
      else none
termination_by Predicate.remainingAt file.prefixBytes state.position
decreasing_by exact _advanced

theorem StoredObjectsAt.complete {region file arguments ctx s readers state before result}
    (source : StoredObjectsAt region file arguments ctx s readers state before result) :
    readStoredObjects region file arguments ctx s readers state before = some result := by
  induction source with
  | done positive stop => rw [readStoredObjects, ite_eq_right positive, ite_eq_left stop]
  | step positive more selected advanced _ ih =>
    rw [readStoredObjects, ite_eq_right positive, ite_eq_right (not_not_intro more), selected]
    simp only [dite_eq_left advanced, ih, Option.map_some]

theorem readStoredObjects_source {region file arguments ctx s readers state before result}
    (read : readStoredObjects region file arguments ctx s readers state before = some result) :
    StoredObjectsAt region file arguments ctx s readers state before result := by
  rw [readStoredObjects] at read
  split at read
  · contradiction
  · rename_i positive
    split at read
    · rename_i stop
      cases read
      exact .done positive stop
    · rename_i more
      split at read
      · contradiction
      · rename_i selected chosen
        dsimp only at read
        split at read
        · rename_i advanced
          obtain ⟨tail, ran, rfl⟩ := Option.map_eq_some_iff.mp read
          exact .step positive (by omega) chosen advanced (readStoredObjects_source ran)
        · contradiction
termination_by Predicate.remainingAt file.prefixBytes state.position
decreasing_by all_goals assumption

theorem readStoredObjects_iff {region file arguments ctx s readers state before result} :
    readStoredObjects region file arguments ctx s readers state before = some result ↔
      StoredObjectsAt region file arguments ctx s readers state before result :=
  ⟨readStoredObjects_source, StoredObjectsAt.complete⟩

theorem StoredObjectsAt.locations {region file arguments ctx s readers state before result}
    (source : StoredObjectsAt region file arguments ctx s readers state before result) :
    ∀ d ∈ result.rows, d.site.unit = file.kind ∧ state.position - (file.first - 1) ≤ d.site.span.first := by
  induction source with
  | done => simp
  | @step state before selected tail _ _ _ advanced _ ih =>
    intro d member
    rcases List.mem_cons.mp member with rfl | later
    · rw [selected.val.site file state s (s.caller ctx before)]
      exact ⟨rfl, Nat.le_refl _⟩
    · have progressed : state.position ≤ (selected.val.control file state (s.caller ctx before)).position := by
        unfold Predicate.remainingAt at advanced
        omega
      obtain ⟨unit, start⟩ := ih d later
      exact ⟨unit, Nat.le_trans (Nat.sub_le_sub_right progressed _) start⟩

theorem StoredObjectsAt.beginToken {region file arguments ctx s readers state before result}
    (source : StoredObjectsAt region file arguments ctx s readers state before result) :
    result.control.position ≠ 0 ∧ Compose.fixedAfter file.prefixBytes result.control.position "begin" true ≠ 0 := by
  induction source with
  | done positive stop => exact ⟨positive, stop⟩
  | step _ _ _ _ _ ih => exact ih

/-- Both the admission result and the runtime trace are recovered from the same
source reads. A later RHS sees the value installed in this execution, including
any interval-valued array or String snapshot produced by an earlier row. -/
theorem StoredObjectsAt.execute {region file arguments ctx s readers start initial result}
    (source : StoredObjectsAt region file arguments ctx s readers start initial result)
    (layout : s.layout = localLayout) (earlier : EarlierBodiesReady ctx.schema s.earlier)
    (original : ∀ {state before r}, StoredPrefix file ctx state before →
      StoredObject.ReadBy file arguments state before ctx s (readers state before) r →
      r.Original file state (s.caller ctx before) (readers state before))
    (first : file.first ≤ start.position) (bounded : start.position ≤ file.prefixBytes.length + 1)
    (prior : StoredPrefix file ctx start initial) {args stores} (entry : Inputs.Fits args ctx) (fits : Facts.Fits initial args stores) :
    Formed ctx initial result.rows ∧ checkDeclarations ctx initial result.rows = some result.facts ∧
      StoredPrefix file ctx result.control result.facts ∧
      ∃ out, executeDeclarations args stores result.rows = some out ∧ result.facts.Fits args out ∧
        Extends initial stores result.facts out ∧ Trace ctx args initial stores result.rows result.facts out := by
  induction source generalizing stores with
  | done => exact ⟨trivial, rfl, prior, stores, rfl, fits, .refl _ _, .done _ _⟩
  | @step state before selected tail _ _ _ _ rest ih =>
    let r := selected.val
    let d := r.row file state s
    have step := r.step selected.property first bounded prior layout (original prior selected.property) earlier
    obtain ⟨v, evaluated, matched, fitAfter, preserved, _⟩ := Declaration.execute entry fits step.form step.admitted
    have next := step.nextPrefix fits matched
    obtain ⟨formed, checked, finalPrefix, out, ran, finalFit, remaining, trace⟩ :=
      ih (Nat.le_trans first (Nat.le_of_lt step.span.2.1)) step.span.2.2 next fitAfter
    have order : ∀ other ∈ tail.rows, d.site.unit = other.site.unit ∧ d.site.span.after ≤ other.site.span.first := by
      intro other member
      obtain ⟨unit, start⟩ := rest.locations other member
      change (r.row file state s).site.unit = _ ∧ (r.row file state s).site.span.after ≤ _
      rw [r.site file state s (s.caller ctx before)]
      exact ⟨unit.symm, start⟩
    refine ⟨⟨step.form, order, ?_⟩, ?_, finalPrefix, out, ?_, finalFit, preserved.trans remaining,
      .step step.admitted evaluated matched fitAfter trace⟩
    · intro a admitted
      cases Option.some.inj (step.admitted.symm.trans admitted)
      exact formed
    · change ((d.admit ctx before).bind _) = some tail.facts
      rw [step.admitted, Option.bind_some]
      exact checked
    · change ((d.read args stores).bind _) = some out
      rw [show d.read args stores = some v from evaluated, Option.bind_some, ite_eq_left (d.target.conforms_of_match _ _ _ matched)]
      exact ran

end Silver.ScalarFunctions.Initializers
