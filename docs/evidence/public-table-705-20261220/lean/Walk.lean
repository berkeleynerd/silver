import Silver.Installation

namespace Silver.Walk705
open Compose Gaps ScalarFunctions ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed MainWalk MainPhysical

/-- Only the expected alternative is visible. The returned native parser,
    body, row, checks and control tables are deliberately erased. -/
inductive Tag | subtype | procedure | object

def tag {α} : Option (MainDispatch.Choice α) → Option Tag
  | some (.typeDecl .subtype _) => some .subtype
  | some (.procedure _) => some .procedure
  | some (.object _) => some .object
  | _ => none

/-- Inspect the begin test and chosen alternative successively. A real
    step supplies the input to the next test. This condition alone does
    not supply any steps or imply successful compilation. -/
def follows (p : MainWalk.Program) : List Tag → MainWalk.Cursor → Prop
  | [], s => fixedAfter p.file.prefixBytes s.parser.position "begin" true ≠ 0
  | kind :: rest, s =>
    fixedAfter p.file.prefixBytes s.parser.position "begin" true = 0 ∧
    tag (p.choose s) = some kind ∧
    ∀ {m row checks}, Step p s m row checks → follows p rest m

noncomputable abbrev program (t : Source) :=
  originalMain (.single t) [] .empty {} none {}

abbrev start (t : Source) := singleStart (singleHeader t false) 1

def Tags (t : Source) : Prop :=
  follows (program t) [.subtype, .procedure, .object] (start t)

def result (p : MainWalk.Program) (s m : MainWalk.Cursor) : Option Tag → Prop
  | some .subtype =>
    m.parser = subtypeDeclarationAt p.file.prefixBytes s.parser p.arguments ∧ m.parser.position ≠ 0
  | some .procedure =>
    m.parser = ProcedureBodyNative.declaration p.procedure p.file.prefixBytes s.parser p.arguments ∧
      m.parser.position ≠ 0
  | some .object => m.parser.procedures = s.parser.procedures
  | none => True

attribute [local irreducible] subtypeDeclarationAt arrayTypeDeclarationAt ProcedureBodyNative.declaration

theorem readSubtype {t args state next}
    (parsed : readMainType t args state = some (.subtype, next)) :
    next = subtypeDeclarationAt t state args ∧ next.position ≠ 0 := by
  dsimp only [readMainType] at parsed
  split at parsed
  · cases parsed
  · split at parsed
    · cases parsed
      exact ⟨rfl, by assumption⟩
    · contradiction

theorem recover {p s m row checks} (step : Step p s m row checks) :
    result p s m (tag (p.choose s)) := by
  cases step with
  | object r chosen =>
    rw [chosen]
    exact (MainCatalog.objectFields p.file s.parser ((p.scope s).caller p.context s.facts) r.val).procedures
  | @typeDecl kind next chosen =>
    rw [chosen]
    cases kind with
    | array => trivial
    | subtype => exact readSubtype (MainDispatch.choose_source chosen)
  | procedure _ _ chosen _ _ =>
    rw [chosen]
    exact MainDispatch.choose_source chosen
  | ordinary _ _ chosen _ _ | expression _ chosen => rw [chosen]; trivial

theorem advance {p observed s final decls checks kind rest}
    (path : Walk p observed s final decls checks) (shape : follows p (kind :: rest) s) :
    ∃ m rows obligations, result p s m (some kind) ∧
      follows p rest m ∧ Walk p observed m final rows obligations := by
  rw [follows] at shape
  cases path with
  | done _ _ stop => exact False.elim (stop shape.1)
  | next _ _ _ step tail =>
    have actual := recover step
    rw [shape.2.1] at actual
    exact ⟨_, _, _, actual, shape.2.2 step, tail⟩

theorem finish {p observed s final decls checks}
    (path : Walk p observed s final decls checks) (shape : follows p [] s) : final = s := by
  rw [follows] at shape
  cases path with
  | done => rfl
  | next _ more _ _ _ => exact False.elim (shape more)

theorem directWalk {t option final rows checks}
    (path : DeclarationPath (.single t) [] .empty {} {} (start t) false option final rows checks) :
    ∃ observed, Walk (program t) observed (start t) final rows checks := by
  cases path with
  | direct scan => exact ⟨_, scan.path⟩

attribute [local irreducible] singleHeader Single.formResult formalTypeAt procedureHeaderInitial
  Installation.installedTable Defining.read

theorem ofReading {t form} (body : Single.Reading t form) (direct : form = .direct) :
    ∃ observed, Walk (program t) observed (start t) body.final body.rows (some body.initial) := by
  subst form
  exact directWalk (t := t) body.declarations.path

theorem selected {k tail rows} (h : Layout k tail rows) {budget out}
    (reading : Single.SelectedCompilation budget (natBytes (bytes tail rows)) out) :
    let t := natBytes (bytes tail rows)
    ∃ observed, Walk (program t) observed (start t) reading.main.final
      reading.main.rows (some reading.main.initial) := by
  have direct : reading.form = .direct := by
    cases which : reading.form with
    | direct => rfl
    | argument =>
      have bad := reading.selection.context.2 (by rw [which]; rfl)
      have ctx : Names.readContext (natBytes (bytes tail rows)) =
          ⟨cursor rows 3, true, false, false, false⟩ := (Entry705.header h).1
      rw [ctx] at bad
      contradiction
  exact ofReading reading.main direct

def SubtypeStep (tail : ReportMatch.Bytes) (rows : Rows) : Prop :=
  let t := natBytes (bytes tail rows)
  ∀ s : ParserState, s.position = cursor rows 12 →
      (subtypeDeclarationAt t s false).position ≠ 0 →
    (subtypeDeclarationAt t s false).position = cursor rows 21 ∧
    (subtypeDeclarationAt t s false).procedures = s.procedures

abbrev value (t : Source) (rows : Rows) :=
  formalTypeAt t (procedureHeaderInitial t (subtypeDeclarationAt t (start t).parser false))
    (cursor rows 28)

/-- Use all three actual steps of the chosen compilation. The subtype
    fixes the first procedure cursor and its empty pool. The only object
    preserves that procedure's complete metadata through the begin test. -/
theorem walkTable {k tail rows} (h : Layout k tail rows) (small : SubtypeStep tail rows)
    {observed final decls checks} (path : Walk (program (natBytes (bytes tail rows))) observed
      (start (natBytes (bytes tail rows))) final decls checks)
    (tags : Tags (natBytes (bytes tail rows))) :
    let t := natBytes (bytes tail rows)
    ∃ p f effects, Defining.read (bytes tail rows) = some (Defining.entry p f) ∧
      final.parser.procedures = Installation.installedTable p f (value t rows) effects := by
  let t := natBytes (bytes tail rows)
  let first := (start t).parser
  let before := subtypeDeclarationAt t first false
  let calls := (program t).procedure
  unfold Tags at tags
  obtain ⟨m, _, _, one, rest, later⟩ := advance path tags
  obtain ⟨n, _, _, two, last, suffix⟩ := advance later rest
  obtain ⟨o, _, _, three, stop, done⟩ := advance suffix last
  have endAt := finish done stop
  change m.parser = before ∧ m.parser.position ≠ 0 at one
  change n.parser = ProcedureBodyNative.declaration calls t m.parser false ∧ n.parser.position ≠ 0 at two
  change o.parser.procedures = n.parser.procedures at three
  have subtypeOk : before.position ≠ 0 := one.1 ▸ one.2
  have entered : first.position = cursor rows 12 := (Entry705.header h).2.1
  obtain ⟨firstProc, empty⟩ := small first entered subtypeOk
  rw [one.1] at two
  have procOk : (ProcedureBodyNative.declaration calls t before false).position ≠ 0 := two.1 ▸ two.2
  obtain ⟨p, f, effects, source, written⟩ := Installation.install h calls before false firstProc empty procOk
  refine ⟨p, f, effects, source, ?_⟩
  exact (congrArg (fun a : MainWalk.Cursor => a.parser.procedures) endAt).trans
    (three.trans ((congrArg ParserState.procedures two.1).trans written))

theorem selectedTable {k tail rows} (h : Layout k tail rows) (small : SubtypeStep tail rows)
    {budget out} (reading : Single.SelectedCompilation budget (natBytes (bytes tail rows)) out)
    (tags : Tags (natBytes (bytes tail rows))) :
    let t := natBytes (bytes tail rows)
    ∃ p f effects, Defining.read (bytes tail rows) = some (Defining.entry p f) ∧
      out.procedures = Installation.installedTable p f (value t rows) effects := by
  obtain ⟨_, path⟩ := selected h reading
  obtain ⟨p, f, effects, source, written⟩ := walkTable h small path tags
  exact ⟨p, f, effects, source, reading.procedures.trans written⟩

theorem table {k tail rows} (h : Layout k tail rows) (small : SubtypeStep tail rows)
    (accepted : (Single.physicalResults (natBytes (bytes tail rows))).accepts = true)
    (tags : Tags (natBytes (bytes tail rows))) :
    let t := natBytes (bytes tail rows)
    ∃ p f effects, Defining.read (bytes tail rows) = some (Defining.entry p f) ∧
      (Single.physicalResults t).procedures = Installation.installedTable p f (value t rows) effects := by
  obtain ⟨reading, _⟩ := Single.admitted_execution accepted
  exact selectedTable h small reading tags

end Silver.Walk705
