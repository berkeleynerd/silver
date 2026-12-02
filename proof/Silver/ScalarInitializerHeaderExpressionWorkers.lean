module

public import Silver.ScalarExecutableMainCallees
public import Silver.ScalarInitializerExpressionWorker

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ConditionNative ConditionNative.Reached ExpressionFunctions

private theorem expressionAtStep {p s next row checks head body}
    {step : Step p s next row checks} (selected : RoutineStep step head)
    (member : LocalRoutine.expression body ∈ head) : ExpressionAt p s body := by
  cases selected with
  | object | typeDecl => cases member
  | ordinary | procedure => simp at member
  | expression =>
    cases List.mem_singleton.mp member
    assumption

/-- An expression-function inventory entry names its written declaration
and the physical result read with that declaration's installed formals. -/
def ExpressionInventory (w : PhysicalWorkers) (p : MainWalk.Program) (routines : List LocalRoutine) : Prop :=
  ∀ body, LocalRoutine.expression body ∈ routines → ∃ cursor, ExpressionAt p cursor body ∧
    ExpressionWorkers w p.file cursor.parser p.arguments body

private theorem walkExpressions (physical : PhysicalLibrary) {p : MainWalk.Program} {observed s final rows checks}
    {path : Walk p observed s final rows checks} {routines} (kept : RoutineWalk path routines)
    (original : p.file.Valid) (legal : Expressions.ValidText p.file.prefixBytes)
    (first : p.file.first ≤ s.parser.position) (bound : s.parser.position ≤ p.file.prefixBytes.length + 1)
    (frame : NativeFrame p s) (seed : Ready p s) {args stores}
    (entry : args.Fits p.context) (fit : s.facts.Fits args stores) :
    ExpressionInventory physical.toPhysicalWorkers p routines := by
  induction kept generalizing stores with
  | done => intro body absent; cases absent
  | @next s mid final row rows hc tc positive before seen step walk head tail one two ih =>
    intro body member
    rcases List.mem_append.mp member with now | later
    · have decl := expressionAtStep one now
      exact ⟨s, decl, expressionWorkers physical decl original legal first frame.functions.locals⟩
    · have checked := step.checked original first bound seed entry fit
      obtain ⟨next, _, fitted⟩ := checked.execution
      exact ih (Nat.le_trans first (Nat.le_of_lt checked.advances)) checked.bounded
        (frame.next step seed checked.ready checked.bounded) checked.ready fitted body later

theorem DeclarationPath.expressionReaders {file schema globals bits library header arguments option final rows checks routines}
    {path : DeclarationPath file schema globals bits library header arguments option final rows checks}
    (source : HeaderRoutines path routines) (physical : PhysicalLibrary)
    (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes) :
    ExpressionInventory physical.toPhysicalWorkers (originalMain file schema globals bits option library) routines := by
  cases source with
  | @direct _ _ _ _ scan walk | @argument _ _ _ _ _ _ _ scan walk =>
    obtain ⟨args, stores, entry, fit⟩ := scan.initialStores
    exact walkExpressions physical walk original legal scan.first scan.bounded scan.initialFrame.toNativeFrame scan.ready entry fit

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
