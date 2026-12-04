module

public import Silver.ScalarInitializerMainWalk

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainWalk
open Occurrence Predicate Compose

def appendChecks (first second : Option (List Predicate.Check)) : Option (List Predicate.Check) := do
  let left ← first
  let right ← second
  return left ++ right

private theorem appendChecks_discharged {first second}
    (left : MainDispatch.Discharged first) (right : MainDispatch.Discharged second) :
    MainDispatch.Discharged (appendChecks first second) := by
  obtain ⟨a, rfl, earlier⟩ := left
  obtain ⟨b, rfl, later⟩ := right
  refine ⟨a ++ b, rfl, fun check found => (List.mem_append.mp found).elim (earlier check) (later check)⟩

/-- Every nonempty iteration has the original dispatch result, the reached
prefix and its source checks. The native begin test stops this traversal. -/
inductive Walk (p : Program) (observed : Cursor → Prop) : Cursor → Cursor → List Declaration → Option (List Predicate.Check) → Prop
  | done (s : Cursor) : s.parser.position ≠ 0 → fixedAfter p.file.prefixBytes s.parser.position "begin" true ≠ 0 →
      Walk p observed s s [] (some [])
  | next {s middle final row rest headChecks tailChecks} : s.parser.position ≠ 0 →
      fixedAfter p.file.prefixBytes s.parser.position "begin" true = 0 →
      observed s → Step p s middle row headChecks → Walk p observed middle final rest tailChecks →
      Walk p observed s final (row.toList ++ rest) (appendChecks headChecks tailChecks)

abbrev At (p : Program) := Walk p p.ObjectResults

private theorem leading {p : Program} {s middle : Cursor} {row : Option Declaration} {rest : List Declaration}
    (source : SourceRow p s middle row) (advance : s.parser.position < middle.parser.position)
    (locations : ∀ d ∈ rest, d.site.unit = p.file.kind ∧
      middle.parser.position - (p.file.first - 1) ≤ d.site.span.first) :
    ∀ d ∈ row.toList ++ rest, d.site.unit = p.file.kind ∧
      s.parser.position - (p.file.first - 1) ≤ d.site.span.first := by
  intro d member
  rcases List.mem_append.mp member with first | later
  · cases row with
    | none => cases first
    | some written =>
      have eq : d = written := List.mem_singleton.mp first
      subst d
      rw [source.1]
      exact ⟨rfl, Nat.le_refl _⟩
  · obtain ⟨unit, lo⟩ := locations d later
    exact ⟨unit, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_of_lt advance) _) lo⟩

private theorem appendRow {p : Program} {s middle final : Cursor} {row : Option Declaration} {rest : List Declaration}
    (source : SourceRow p s middle row)
    (locations : ∀ d ∈ rest, d.site.unit = p.file.kind ∧ middle.parser.position - (p.file.first - 1) ≤ d.site.span.first)
    (tailForm : Formed p.context middle.facts rest) (tailRead : checkDeclarations p.context middle.facts rest = some final.facts) :
    Formed p.context s.facts (row.toList ++ rest) ∧ checkDeclarations p.context s.facts (row.toList ++ rest) = some final.facts := by
  cases row with
  | none =>
    have same : middle.facts = s.facts := source
    exact ⟨same ▸ tailForm, same ▸ tailRead⟩
  | some d =>
    obtain ⟨site, form, value, read, next⟩ := source
    refine ⟨⟨form, ?_, ?_⟩, ?_⟩
    · intro later member
      obtain ⟨unit, atLeast⟩ := locations later member
      rw [site]
      exact ⟨unit.symm, atLeast⟩
    · intro candidate accepted
      cases Option.some.inj (accepted.symm.trans read)
      exact next ▸ tailForm
    · change ((d.admit p.context s.facts).bind _) = some final.facts
      rw [read, Option.bind_some, ← next]
      exact tailRead

/-- Beginning with actual stored values, form and check every written object,
type, expression function, ordinary function and procedure in order. The
outer frame at begin contains precisely the executed initializer values. Its
callable environments contain precisely the completed source declarations. -/
theorem Walk.elaboration {p observed initial final rows checks} (path : Walk p observed initial final rows checks)
    (valid : p.file.Valid) (first : p.file.first ≤ initial.parser.position)
    (bounded : initial.parser.position ≤ p.file.prefixBytes.length + 1) (seed : Ready p initial)
    {args start} (entry : args.Fits p.context) (fit : initial.facts.Fits args start) :
    Ready p final ∧ ObjectElaboration p.file p.context initial.facts args start ⟨final.parser, final.facts, rows⟩ checks ∧
      ∀ d ∈ rows, d.site.unit = p.file.kind ∧ initial.parser.position - (p.file.first - 1) ≤ d.site.span.first := by
  induction path generalizing start with
  | done s positive stop =>
    exact ⟨seed, ⟨stop, trivial, rfl, seed.objects, ⟨[], rfl, by simp⟩,
      start, rfl, fit, .refl _ _, .done _ _⟩, by simp⟩
  | @next s middle final row rest headChecks tailChecks _ _ _ head _ ih =>
    have step := head.checked valid first bounded seed entry fit
    obtain ⟨reached, _, applied⟩ := step.execution
    obtain ⟨finished, tail, positions⟩ := ih (Nat.le_trans first (Nat.le_of_lt step.advances))
      step.bounded step.ready applied
    obtain ⟨formed, admitted⟩ := appendRow step.rowSource positions tail.formed tail.admitted
    refine ⟨finished, ⟨tail.beginToken, formed, admitted, finished.objects,
      appendChecks_discharged step.obligations tail.obligations,
      ordered_execution entry formed admitted fit⟩, leading step.rowSource step.advances positions⟩

abbrev At.elaboration {p initial final rows checks} (path : At p initial final rows checks) := Walk.elaboration path

end Silver.ScalarFunctions.Initializers.MainWalk
