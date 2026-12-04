module

public import Silver.ScalarInitializerMainSequence

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainWalk
open Occurrence Predicate Compose MainDispatch

theorem Step.native {p s next row checks} (source : Step p s next row checks) (outputs : p.ObjectResults s) :
    MainDispatch.declaration p.native p.file.prefixBytes s.parser p.arguments p.library = next.parser := by
  have same := MainDispatch.declaration_choice outputs
  change MainDispatch.declaration p.native p.file.prefixBytes s.parser p.arguments p.library =
    project (Choice.control (fun r : p.Object s => r.val.control p.file s.parser ((p.scope s).caller p.context s.facts))) (p.choose s) at same
  cases source with
  | object _ chosen | typeDecl chosen | ordinary _ _ chosen _ _ | procedure _ _ chosen _ _ | expression _ chosen =>
    rw [chosen] at same
    exact same

theorem Walk.positive {p observed s final rows checks} (path : Walk p observed s final rows checks) : s.parser.position ≠ 0 := by
  cases path with
  | done _ positive _ | next positive _ _ _ _ => exact positive

theorem At.positive {p s final rows checks} (path : At p s final rows checks) : s.parser.position ≠ 0 := Walk.positive path

theorem At.native {p s final rows checks} (path : At p s final rows checks) :
    Iterations p.file.prefixBytes (fun frame => declaration p.native p.file.prefixBytes frame p.arguments p.library) s.parser final.parser := by
  induction path with
  | done _ positive stop => exact .done positive stop
  | next positive more objects step tail ih =>
    have chosen := step.native objects
    refine .next positive more (chosen ▸ tail.positive) ?_
    rw [chosen]
    exact ih

/-- Fuel is bounded by the remaining original bytes. The strictly advancing
variant follows from this source reading, including callable/type iterations
which have no runtime object row. -/
theorem At.scanner {p s final rows checks} (path : At p s final rows checks)
    (valid : p.file.Valid) (first : p.file.first ≤ s.parser.position) (bounded : s.parser.position ≤ p.file.prefixBytes.length + 1)
    (ready : Ready p s) {args stores} (entry : args.Fits p.context) (fit : s.facts.Fits args stores) :
    ∀ fuel, remainingAt p.file.prefixBytes s.parser.position < fuel →
      scan p.file.prefixBytes (fun frame => declaration p.native p.file.prefixBytes frame p.arguments p.library) fuel s.parser = final.parser := by
  induction path generalizing stores with
  | done s positive stop =>
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ n => rw [scan, ite_eq_right positive, ite_eq_left stop]
  | @next s middle final row rest head tailChecks positive more objects step tail ih =>
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ n =>
      have chosen := step.native objects
      have verified := step.checked valid first bounded ready entry fit
      obtain ⟨next, _, fits⟩ := verified.execution
      have smaller : remainingAt p.file.prefixBytes middle.parser.position < remainingAt p.file.prefixBytes s.parser.position := by
        have bound := verified.bounded
        have advance := verified.advances
        unfold remainingAt
        omega
      rw [scan, ite_eq_right positive, ite_eq_right (not_not_intro more), chosen, ite_eq_right tail.positive]
      exact ih (Nat.le_trans first (Nat.le_of_lt verified.advances)) verified.bounded verified.ready fits n (by omega)

end Silver.ScalarFunctions.Initializers.MainWalk
