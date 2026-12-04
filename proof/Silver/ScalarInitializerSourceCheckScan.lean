module

public import Silver.ScalarInitializerObjectObligations
public import Silver.ScalarInitializerSourceHeaderChecks

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Integer

def StoredObject.sourceChecks (file : OriginalFile) (state : Compose.ParserState) (before : Facts)
    (ctx : EntryContext) (s : Scope) (r : StoredObject) : List Predicate.Check :=
  (r.headerChecks file state before).map .scalarDeclaration ++
    ((r.row file state s).initializerChecks ctx before).map .path

/-- The original declaration dispatcher fixes the order of the emitted
schemas as well as the control and store for the next RHS. The written
subtype bounds and singleton aggregate choice precede the value checks. -/
def readStoredChecks (region : StoredRegion) (file : OriginalFile) (arguments : Bool) (ctx : EntryContext)
    (s : Scope) (readers : Compose.ParserState → Facts → StoredReaders file) (state : Compose.ParserState) (before : Facts) :
    Option (List Predicate.Check) :=
  if state.position = 0 then none
  else if Compose.fixedAfter file.prefixBytes state.position "begin" true ≠ 0 then some []
  else match readStoredObject region file arguments state before ctx s (readers state before) with
    | none => none
    | some selected =>
      let next := selected.val.control file state (s.caller ctx before)
      if _advanced : Predicate.remainingAt file.prefixBytes next.position < Predicate.remainingAt file.prefixBytes state.position then
        (readStoredChecks region file arguments ctx s readers next (selected.val.after file state s ctx before)).map
          (selected.val.sourceChecks file state before ctx s ++ ·)
      else none
termination_by Predicate.remainingAt file.prefixBytes state.position
decreasing_by exact _advanced

theorem StoredObjectsAt.sourceChecks {region file arguments ctx s readers state before result}
    (source : StoredObjectsAt region file arguments ctx s readers state before result)
    (layout : s.layout = localLayout) (earlier : EarlierBodiesReady ctx.schema s.earlier)
    (original : ∀ {state before r}, StoredPrefix file ctx state before →
      StoredObject.ReadBy file arguments state before ctx s (readers state before) r →
      r.Original file state (s.caller ctx before) (readers state before))
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (seed : StoredPrefix file ctx state before) {args stores} (entry : Inputs.Fits args ctx)
    (fits : Facts.Fits before args stores) :
    ∃ checks, readStoredChecks region file arguments ctx s readers state before = some checks ∧
      ∀ check ∈ checks, check.InFragment := by
  induction source generalizing stores with
  | done positive finished =>
    exact ⟨[], by rw [readStoredChecks, ite_eq_right positive, ite_eq_left finished], by simp⟩
  | @step state before selected tail positive more found advanced _ ih =>
    let r := selected.val
    have sourceStep := r.step selected.property first bound seed layout (original seed selected.property) earlier
    obtain ⟨v, _, matched, nextFit, _⟩ := Declaration.execute entry fits sourceStep.form sourceStep.admitted
    have following := sourceStep.nextPrefix fits matched
    obtain ⟨suffix, parsed, proved⟩ := ih (Nat.le_trans first (Nat.le_of_lt sourceStep.span.2.1))
      sourceStep.span.2.2 following nextFit
    have header := r.headerChecks_discharge selected.property bound seed
    have rhs := (r.row file state s).initializerChecks_discharge sourceStep.form sourceStep.admitted
    refine ⟨r.sourceChecks file state before ctx s ++ suffix, ?_, ?_⟩
    · rw [readStoredChecks, ite_eq_right positive, ite_eq_right (not_not_intro more), found]
      simp only [dite_eq_left advanced, parsed, Option.map_some, r]
    · intro check member
      rcases List.mem_append.mp member with current | later
      · rcases List.mem_append.mp current with scalar | value
        · obtain ⟨obligation, inHeader, rfl⟩ := List.mem_map.mp scalar
          exact List.all_eq_true.mp header obligation inHeader
        · obtain ⟨obligation, inRhs, rfl⟩ := List.mem_map.mp value
          exact List.all_eq_true.mp rhs obligation inRhs
      · exact proved _ later

end Silver.ScalarFunctions.Initializers
