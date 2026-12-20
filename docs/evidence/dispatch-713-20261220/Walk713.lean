import Silver.Procedure713

namespace Silver.Dispatch713
open Gaps Compose ScalarFunctions ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed MainWalk Entry705 Walk705

theorem stepAt {p observed s final decls checks}
    (path : Walk p observed s final decls checks)
    (more : fixedAfter p.file.prefixBytes s.parser.position "begin" true = 0) :
    ∃ m row head rest tail, Step p s m row head ∧ Walk p observed m final rest tail := by
  cases path with
  | done _ _ last => exact False.elim (last more)
  | next _ _ _ step later => exact ⟨_, _, _, _, _, step, later⟩

theorem subtypeCursor {p : MainWalk.Program} {s m row checks}
    (tagged : tag (p.choose s) = some .subtype) (step : Step p s m row checks) :
    m = {s with parser := subtypeDeclarationAt p.file.prefixBytes s.parser p.arguments} ∧
      m.parser.position ≠ 0 := by
  cases step with
  | @typeDecl kind next choice =>
    cases kind with
    | subtype =>
      obtain ⟨eq, ok⟩ := readSubtype (MainDispatch.choose_source choice)
      exact ⟨by rw [eq], ok⟩
    | array => rw [choice] at tagged; simp [tag] at tagged
  | object _ choice | procedure _ _ choice _ _ | ordinary _ _ choice _ _ | expression _ choice =>
    rw [choice] at tagged
    simp [tag] at tagged

theorem subtypeTypes {s : ParserState} (empty : s.arrayNames.types = []) (t args) :
    (subtypeDeclarationAt t s args).arrayNames.types = [] := by
  dsimp only [subtypeDeclarationAt]
  split
  · rfl
  · exact empty

theorem objectStep {p : MainWalk.Program} {s m row checks k rows}
    (src : Script k rows p.file.prefixBytes)
    (entry : s.parser.position = cursor rows 51) (empty : s.parser.arrayNames.types = [])
    (tagged : tag (p.choose s) = some .object) (step : Step p s m row checks) :
    m.parser.position = cursor rows 57 := by
  cases step with
  | object r _ => exact valueAfter src entry empty r.property
  | @typeDecl kind _ choice => rw [choice] at tagged; cases kind <;> simp [tag] at tagged
  | procedure _ _ choice _ _ | ordinary _ _ choice _ _ | expression _ choice =>
    rw [choice] at tagged
    simp [tag] at tagged

theorem objectSuffix {p : MainWalk.Program} {s k rows}
    (src : Script k rows p.file.prefixBytes)
    (entry : s.parser.position = cursor rows 51) (empty : s.parser.arrayNames.types = [])
    (tagged : tag (p.choose s) = some .object) : follows p [.object] s := by
  have value : fixedAfter p.file.prefixBytes s.parser.position "value" true ≠ 0 := by
    rw [entry]
    exact src.hit (i := 51) (w := "value") (word := true) rfl (by decide)
  rw [follows]
  refine ⟨otherWord value (by decide) (by decide) (by decide), tagged, ?_⟩
  intro m row checks step
  rw [follows, objectStep src entry empty tagged step]
  exact src.hit (i := 57) (w := "begin") (word := true) rfl (by decide)

/-- The admitted walk provides an actual choice at each non-begin cursor.
    Procedure witnesses may differ in the local semantic table. Its contents
    are not an input to the Main declaration dispatcher. -/
theorem procedureSuffix {p : MainWalk.Program} {s k rows observed final decls checks}
    (src : Script k rows p.file.prefixBytes) (native : p.procedure = MainPhysical.procedureCalls p.file)
    (entry : s.parser.position = cursor rows 21) (empty : s.parser.procedures = {})
    (types : s.parser.arrayNames.types = [])
    (path : Walk p observed s final decls checks) : follows p [.procedure, .object] s := by
  have word : fixedAfter p.file.prefixBytes s.parser.position "procedure" true ≠ 0 := by
    rw [entry]
    exact src.hit (i := 21) (w := "procedure") (word := true) rfl (by decide)
  have more : fixedAfter p.file.prefixBytes s.parser.position "begin" true = 0 :=
    otherWord word (by decide) (by decide) (by decide)
  obtain ⟨m, _, _, _, _, procedure, later⟩ := stepAt path more
  have bound : s.parser.position ≤ p.file.prefixBytes.length + 1 := by rw [entry]; exact src.bound _
  have chosen := procedureChoice bound word procedure
  obtain ⟨after, _, reached⟩ := procedureStep src native entry empty chosen procedure
  have value : fixedAfter p.file.prefixBytes m.parser.position "value" true ≠ 0 := by
    rw [after]
    exact src.hit (i := 51) (w := "value") (word := true) rfl (by decide)
  obtain ⟨_, _, _, _, _, object, _⟩ := stepAt later
    (otherWord value (by decide) (by decide) (by decide))
  have selected := objectChoice value object
  rw [follows]
  refine ⟨more, chosen, ?_⟩
  intro n row cs step
  obtain ⟨whereAt, same, next⟩ := procedureStep src native entry empty chosen step
  apply objectSuffix src whereAt (same.trans types)
  rw [reached] at selected
  rw [next]
  exact selected

end Silver.Dispatch713
