import Silver.Walk713

namespace Silver.Dispatch713
open Gaps Compose ScalarFunctions ScalarFunctions.Initializers MainPhysical
open MainWalk Walk705 Entry705

attribute [local irreducible] singleHeader subtypeDeclarationAt fixedAfter MainWalk.Program.choose

/-- Recover the original universal successor condition from a single
    selected production traversal of the original bytes. -/
theorem selectedRemaining {k tail rows} (h : Layout k tail rows) {budget out}
    (reading : Single.SelectedCompilation budget (natBytes (bytes tail rows)) out) :
    Remaining (natBytes (bytes tail rows)) := by
  let t := natBytes (bytes tail rows)
  let s := start t
  let p := program t
  obtain ⟨_, path⟩ := selected h reading
  obtain ⟨more, first⟩ := firstChoice h
  obtain ⟨m, _, _, _, _, step, later⟩ := stepAt path more
  obtain ⟨actual, ok⟩ := subtypeCursor first step
  let next := subtypeDeclarationAt t s.parser false
  have after : m = {s with parser := next} := actual
  have accepted : next.position ≠ 0 := by rw [after] at ok; exact ok
  have entry : s.parser.position = cursor rows 12 := (Entry705.header h).2.1
  obtain ⟨position, empty⟩ := subtypeStep h s.parser entry accepted
  have types : next.arrayNames.types = [] := subtypeTypes (s := s.parser) rfl t false
  have src : Script k rows p.file.prefixBytes := ⟨tail, h, rfl⟩
  rw [after] at later
  have rest := procedureSuffix (p := p) src rfl position empty types later
  intro n row checks other
  rw [(subtypeCursor first other).1]
  exact rest

theorem remaining {k tail rows} (h : Layout k tail rows)
    (admitted : (Single.physicalResults (natBytes (bytes tail rows))).accepts = true) :
    Remaining (natBytes (bytes tail rows)) := by
  obtain ⟨reading, _⟩ := Single.admitted_execution admitted
  exact selectedRemaining h reading

/-- Keep the chosen source assurance, the physical text domain and the
    public procedure table of this compilation in the same conclusion. -/
theorem admittedTable {k tail rows} (h : Layout k tail rows)
    (admitted : (Single.physicalResults (natBytes (bytes tail rows))).accepts = true) :
    let t := natBytes (bytes tail rows)
    ∃ reading : Single.SelectedCompilation withinWorkBudget t (Single.physicalResults t),
      reading.SourceAssurance ∧ Expressions.ValidText t ∧ Tags t ∧
      ∃ p f effects, Defining.read (bytes tail rows) = some (Defining.entry p f) ∧
        (Single.physicalResults t).procedures = Installation.installedTable p f (value t rows) effects := by
  obtain ⟨reading, assurance⟩ := Single.admitted_execution admitted
  have tags := observed h (selectedRemaining h reading)
  exact ⟨reading, assurance, (Installation.direct h admitted).2.2, tags, selectedTable h (subtypeStep h) reading tags⟩

/-- Each original is admitted independently. No dispatch premise is needed. -/
theorem publicTransport {k u left v right} (old : Layout k u left) (new : Layout k v right)
    (same : left.map Piece.raw = right.map Piece.raw)
    (a : (Single.physicalResults (natBytes (bytes u left))).accepts = true)
    (b : (Single.physicalResults (natBytes (bytes v right))).accepts = true) :
    ∃ p f p' f', Contains (natBytes (bytes u left)) left p f ∧
      Contains (natBytes (bytes v right)) right p' f' ∧
      Moved left right u v 22 p p' ∧ Moved left right u v 24 f f' :=
  Entry705.publicTransport old new same a b (remaining old a) (remaining new b)

end Silver.Dispatch713
