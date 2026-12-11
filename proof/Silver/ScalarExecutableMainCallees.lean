module

public import Silver.ScalarExecutableCalleeResults
public import Silver.ScalarInitializerMainDeclarationPath

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainWalk
open Compose Predicate Occurrence Occurrence.Mixed ExpressionFunctions Executable

/-- Each callable retains the code used to construct its catalogue entry.
The physical walk also includes local declarations that are never invoked. -/
inductive LocalRoutine where
  | ordinary (declaration : Ordinary.LocalFunction)
  | procedure (declaration : Ordinary.LocalProcedure)
  | expression (body : CheckedBody)

def LocalRoutine.Closed : LocalRoutine → Prop
  | .ordinary d =>
      (∀ row ∈ d.locals.rows, ClosedDeclaration row) ∧ ClosedBlock false d.tail.statements ∧ ClosedInput d.tail.returned.value
  | .procedure d =>
      (∀ row ∈ d.locals.rows, ClosedDeclaration row) ∧ (∀ row ∈ d.outputs, ClosedInput row.input.value) ∧ ClosedBlock true d.statements
  | .expression b => ClosedInput b.result.originalInput.value

/-- The actual chosen declaration determines both the installed callable and
the entry in the source inventory. Type and object steps install no callable. -/
inductive RoutineStep {p : Program} :
    {s next : Cursor} → {row : Option Declaration} → {checks : Option (List Predicate.Check)} →
      Step p s next row checks → List LocalRoutine → Prop
  | object {s r selected} : RoutineStep (Step.object (p := p) s r selected) []
  | typeDecl {s kind next selected} : RoutineStep (@Step.typeDecl p s kind next selected) []
  | ordinary {s next d lengths after file chosen parsed native} :
      RoutineStep (@Step.ordinary p s next d lengths after file chosen parsed native) [.ordinary d]
  | procedure {s next d lengths after file chosen parsed native} :
      RoutineStep (@Step.procedure p s next d lengths after file chosen parsed native) [.procedure d]
  | expression {s body next original chosen} :
      RoutineStep (@Step.expression p s body next original chosen) [.expression body]

theorem Step.routineStep {p s next row checks} (step : Step p s next row checks) :
    ∃ routines, RoutineStep step routines := by
  cases step with
  | object _ chosen => exact ⟨_, .object (selected := chosen)⟩
  | typeDecl chosen => exact ⟨_, .typeDecl (selected := chosen)⟩
  | ordinary d file chosen parsed native => exact ⟨_, .ordinary (d := d) (file := file) (chosen := chosen) (parsed := parsed) (native := native)⟩
  | procedure d file chosen parsed native => exact ⟨_, .procedure (d := d) (file := file) (chosen := chosen) (parsed := parsed) (native := native)⟩
  | expression source chosen => exact ⟨_, .expression (original := source) (chosen := chosen)⟩

theorem RoutineStep.closed {p s next row checks} {step : Step p s next row checks} {routines}
    (original : RoutineStep step routines) : ∀ routine ∈ routines, routine.Closed := by
  cases original with
  | object | typeDecl => simp
  | @ordinary _ _ _ _ _ _ source _ =>
    intro routine member
    cases List.mem_singleton.mp member
    exact localFunctionClosed source
  | @procedure _ _ _ _ _ _ source _ =>
    intro routine member
    cases List.mem_singleton.mp member
    exact localProcedureClosed source
  | @expression _ _ source _ =>
    intro routine member
    cases List.mem_singleton.mp member
    exact localExpressionClosed source

/-- A source-ordered list covers every physical header step through the
original begin, with the same intermediate catalogues and check lists. -/
inductive RoutineWalk {p : Program} {observed : Cursor → Prop} :
    {s final : Cursor} → {rows : List Declaration} → {checks : Option (List Predicate.Check)} →
      Walk p observed s final rows checks → List LocalRoutine → Prop
  | done {s pos began} : RoutineWalk (@Walk.done p observed s pos began) []
  | next {s middle final row rows hc tc positive before seen}
      {step : Step p s middle row hc} {walk : Walk p observed middle final rows tc} {head tail} :
      RoutineStep step head → RoutineWalk walk tail →
      RoutineWalk (Walk.next positive before seen step walk) (head ++ tail)

theorem Walk.routines {p observed s final rows checks} (path : Walk p observed s final rows checks) :
    ∃ routines, RoutineWalk path routines := by
  induction path with
  | done _ pos began => exact ⟨[], .done (pos := pos) (began := began)⟩
  | next pos before seen step walk ih =>
    obtain ⟨head, kept⟩ := step.routineStep
    obtain ⟨tail, later⟩ := ih
    exact ⟨head ++ tail, .next (positive := pos) (before := before) (seen := seen) (step := step) (walk := walk) kept later⟩

theorem RoutineWalk.closed {p observed s final rows checks} {walk : Walk p observed s final rows checks} {routines}
    (original : RoutineWalk walk routines) : ∀ routine ∈ routines, routine.Closed := by
  induction original with
  | done => simp
  | next first _ later => exact fun routine member => (List.mem_append.mp member).elim (first.closed routine) (later routine)

end Silver.ScalarFunctions.Initializers.MainWalk

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence MainWalk

/-- The optional command-line declaration precedes the selected native walk
and contributes no callable. Both header forms retain all remaining rows. -/
inductive HeaderRoutines {file schema globals bits library header} :
    {arguments : Bool} → {option : Option Source} → {final : Cursor} → {rows : List Declaration} →
    {checks : Option (List Predicate.Check)} →
    DeclarationPath file schema globals bits library header arguments option final rows checks → List LocalRoutine → Prop
  | direct {final rows checks routines}
      {scan : ScannedDeclarations (originalMain file schema globals bits none library) header final rows checks} :
      RoutineWalk scan.path routines → HeaderRoutines (DeclarationPath.direct scan) routines
  | argument {fallback after final rows checks routines} {read : readArgument file.prefixBytes header.parser = some (fallback, after)}
      {scan : let p := originalMain file schema globals bits (some fallback) library
        ScannedDeclarations p (argumentCursor p header after) final rows checks} :
      RoutineWalk scan.path routines → HeaderRoutines (DeclarationPath.argument read scan) routines

def SelectedDeclarations.ClosedCallees {file schema globals bits library header arguments option final rows checks}
    (selected : SelectedDeclarations file schema globals bits library header arguments option final rows checks) : Prop :=
  (∃ routines, HeaderRoutines selected.path routines) ∧
    ∀ routines, HeaderRoutines selected.path routines → ∀ routine ∈ routines, routine.Closed

theorem SelectedDeclarations.closedCallees {file schema globals bits library header arguments option final rows checks}
    (selected : SelectedDeclarations file schema globals bits library header arguments option final rows checks) : selected.ClosedCallees := by
  constructor
  · cases selected.path with
    | direct scan =>
      obtain ⟨routines, original⟩ := scan.path.routines
      exact ⟨routines, .direct (scan := scan) original⟩
    | argument read scan =>
      obtain ⟨routines, original⟩ := scan.path.routines
      exact ⟨routines, .argument (read := read) (scan := scan) original⟩
  · intro routines original
    cases original with
    | direct walk | argument walk => exact walk.closed

end Silver.ScalarFunctions.Initializers.MainPhysical
