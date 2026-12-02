module

public import Silver.ScalarInitializerMainPhysical
public import Silver.ScalarInitializerMainInvocation

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Occurrence Occurrence.Mixed Predicate Compose MainDispatch MainWalk NativeObjects

/-- The executable and ghost declaration scanners inspect the current
position and begin token, and feed the returned Parser_State into their
next iteration. Both fields of the state travel through the recurrence. -/
def scan (r : Readers) (p : MainWalk.Program) : Nat → State → State
  | 0, _ => NativeArrayObjects.invalid
  | n + 1, s =>
    if s.control.position = 0 then NativeArrayObjects.invalid
    else if fixedAfter p.file.prefixBytes s.control.position "begin" true ≠ 0 then s
    else
      let next := declaration r p.function p.procedure p.file.prefixBytes s p.arguments p.library
      if next.control.position = 0 then NativeArrayObjects.invalid else scan r p n next

/-- The routine readers supply the original declaration/body evidence only
for a native callable candidate that actually succeeded. Object records,
new array cells, source-check lists and complete declaration paths are
constructed from the raw dispatch below. -/
structure Callables (p : MainWalk.Program) (s : MainWalk.Cursor) : Prop where
  function : (FunctionBodyNative.declaration p.function p.file.prefixBytes s.parser p.arguments).position ≠ 0 →
    (∃ (d : Ordinary.LocalFunction), ∃ lengths after, d.file = p.file ∧
      Ordinary.LocalAt d s.parser p.arguments s.functions (functionHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after ∧
      Ordinary.FunctionObservations d p.function s.parser p.arguments after) ∨ ∃ body, ExpressionAt p s body
  procedure : (ProcedureBodyNative.declaration p.procedure p.file.prefixBytes s.parser p.arguments).position ≠ 0 →
    ∃ (d : Ordinary.LocalProcedure), ∃ lengths after, d.file = p.file ∧
      Ordinary.ProcedureAt d s.parser p.arguments s.functions s.procedures
        (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after ∧
      Ordinary.ProcedureObservations p.procedure d.file.prefixBytes s.parser p.arguments d.locals.control d.bound d.ready after.scan

private theorem selectedStep {r p s} (input : OperandInputs r p s) (routines : Callables p s)
    (count : s.parser.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (accepted : (declaration r p.function p.procedure p.file.prefixBytes (Cursor.state s) p.arguments p.library).control.position ≠ 0) :
    ∃ next row checks, MainWalk.Step p s next row checks ∧
      declaration r p.function p.procedure p.file.prefixBytes (Cursor.state s) p.arguments p.library = Cursor.state next := by
  let native := declaration r p.function p.procedure p.file.prefixBytes (Cursor.state s) p.arguments p.library
  have eqControl := (declaration_control r p.function p.procedure p.file.prefixBytes (Cursor.state s) p.arguments p.library).trans
    (declaration_choice (objects input count))
  change native.control = project (Choice.control (fun row : p.Object s =>
    Control p.file s.parser s.facts p.context (p.scope s) row.val)) (p.choose s) at eqControl
  cases parsed : p.choose s with
  | none => rw [parsed] at eqControl; exact False.elim (accepted (congrArg ParserState.position eqControl))
  | some choice =>
    rw [parsed] at eqControl
    have positive : (nextState p s choice).control.position ≠ 0 := fun zero =>
      accepted ((congrArg ParserState.position eqControl).trans zero)
    have next := chosen input count parsed positive
    cases choice with
    | object row => exact ⟨_, _, _, .object s row parsed, next⟩
    | typeDecl kind result => exact ⟨_, _, _, .typeDecl parsed, next⟩
    | function result =>
      obtain ⟨isResult, advanced⟩ := choose_source parsed
      rcases routines.function (isResult ▸ advanced) with ⟨d, _, _, file, source, observed⟩ | ⟨body, expression⟩
      · exact ⟨_, _, _, .ordinary d file parsed source observed, next⟩
      · exact ⟨_, _, _, .expression expression parsed, next⟩
    | procedure result =>
      obtain ⟨isResult, advanced⟩ := choose_source parsed
      obtain ⟨d, _, _, file, source, observed⟩ := routines.procedure (isResult ▸ advanced)
      exact ⟨_, _, _, .procedure d file parsed source observed, next⟩

/-- No declaration sequence or successor facts are supplied. Starting with
the file's input stores, reconstruct each reached source step from the
successful native scanner, check its obligations, and seed the next step
with the exact newly captured intervals and source-ordered callable prefix. -/
theorem recoverWithProgress {invariant : MainWalk.Cursor → Prop} {r : Readers} {p : MainWalk.Program} {args : Inputs} (file : p.file.Valid) (entry : args.Fits p.context)
    (readers : ∀ s, p.file.first ≤ s.parser.position → s.parser.position ≤ p.file.prefixBytes.length + 1 →
      Ready p s → invariant s → MainPhysical.OperandInputs r p s ∧ Callables p s)
    (preserved : ∀ {s next row checks}, MainWalk.Step p s next row checks → Ready p s → Ready p next → s.parser.position < next.parser.position →
      next.parser.position ≤ p.file.prefixBytes.length + 1 → invariant s → invariant next) (fuel : Nat)
    {s : MainWalk.Cursor} {stores : Stores} (first : p.file.first ≤ s.parser.position)
    (bound : s.parser.position ≤ p.file.prefixBytes.length + 1) (ready : Ready p s) (fit : s.facts.Fits args stores) (initial : invariant s)
    (accepted : (scan r p fuel (Cursor.state s)).control.position ≠ 0) :
    ∃ final rows checks, Walk p (MainPhysical.OperandInputs r p) s final rows checks ∧
      Cursor.state final = scan r p fuel (Cursor.state s) ∧ invariant final := by
  induction fuel generalizing s stores with
  | zero => exact False.elim (accepted rfl)
  | succ n ih =>
    rw [scan] at accepted ⊢
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i position
      rw [ite_eq_right position]
      split at accepted
      · rename_i done
        rw [ite_eq_left done]
        exact ⟨s, [], some [], .done s position done, rfl, initial⟩
      · rename_i more
        rw [ite_eq_right more]
        dsimp only at accepted ⊢
        split at accepted
        · exact False.elim (accepted rfl)
        · rename_i success
          rw [ite_eq_right success]
          obtain ⟨input, callables⟩ := readers s first bound ready initial
          obtain ⟨next, row, head, parsed, exactState⟩ := selectedStep input callables ready.objects.scalars.count success
          rw [exactState] at accepted ⊢
          have checked := parsed.checked file first bound ready entry fit
          obtain ⟨nextStore, _, nextFit⟩ := checked.execution
          obtain ⟨final, rest, tailChecks, tail, output, last⟩ := ih (Nat.le_trans first (Nat.le_of_lt checked.advances))
            checked.bounded checked.ready nextFit (preserved parsed ready checked.ready checked.advances checked.bounded initial) accepted
          exact ⟨final, row.toList ++ rest, appendChecks head tailChecks,
            .next position (by change ¬fixedAfter p.file.prefixBytes s.parser.position "begin" true ≠ 0 at more; omega)
              input parsed tail, output, last⟩

theorem recoverWithDomain {invariant : MainWalk.Cursor → Prop} {r : Readers} {p : MainWalk.Program} {args : Inputs} (file : p.file.Valid) (entry : args.Fits p.context)
    (readers : ∀ s, p.file.first ≤ s.parser.position → s.parser.position ≤ p.file.prefixBytes.length + 1 →
      Ready p s → invariant s → MainPhysical.OperandInputs r p s ∧ Callables p s)
    (preserved : ∀ {s next row checks}, MainWalk.Step p s next row checks → Ready p s → Ready p next →
      next.parser.position ≤ p.file.prefixBytes.length + 1 → invariant s → invariant next) (fuel : Nat)
    {s : MainWalk.Cursor} {stores : Stores} (first : p.file.first ≤ s.parser.position)
    (bound : s.parser.position ≤ p.file.prefixBytes.length + 1) (ready : Ready p s) (fit : s.facts.Fits args stores) (initial : invariant s)
    (accepted : (scan r p fuel (Cursor.state s)).control.position ≠ 0) :
    ∃ final rows checks, Walk p (MainPhysical.OperandInputs r p) s final rows checks ∧
      Cursor.state final = scan r p fuel (Cursor.state s) ∧ invariant final := by
  exact recoverWithProgress file entry readers (fun step before after _ last prior => preserved step before after last prior)
    fuel first bound ready fit initial accepted

theorem recoverWith {invariant : MainWalk.Cursor → Prop} {r : Readers} {p : MainWalk.Program} {args : Inputs} (file : p.file.Valid) (entry : args.Fits p.context)
    (readers : ∀ s, p.file.first ≤ s.parser.position → s.parser.position ≤ p.file.prefixBytes.length + 1 →
      Ready p s → invariant s → MainPhysical.OperandInputs r p s ∧ Callables p s)
    (preserved : ∀ {s next row checks}, MainWalk.Step p s next row checks → invariant s → invariant next) (fuel : Nat)
    {s : MainWalk.Cursor} {stores : Stores} (first : p.file.first ≤ s.parser.position)
    (bound : s.parser.position ≤ p.file.prefixBytes.length + 1) (ready : Ready p s) (fit : s.facts.Fits args stores) (initial : invariant s)
    (accepted : (scan r p fuel (Cursor.state s)).control.position ≠ 0) :
    ∃ final rows checks, Walk p (MainPhysical.OperandInputs r p) s final rows checks ∧
      Cursor.state final = scan r p fuel (Cursor.state s) ∧ invariant final := by
  exact recoverWithDomain (invariant := invariant) file entry readers (fun step _ _ _ prior => preserved step prior) fuel
    first bound ready fit initial accepted

theorem recover {r : Readers} {p : MainWalk.Program} {args : Inputs} (file : p.file.Valid) (entry : args.Fits p.context)
    (readers : ∀ s, p.file.first ≤ s.parser.position → s.parser.position ≤ p.file.prefixBytes.length + 1 →
      Ready p s → MainPhysical.OperandInputs r p s ∧ Callables p s) (fuel : Nat)
    {s : MainWalk.Cursor} {stores : Stores} (first : p.file.first ≤ s.parser.position)
    (bound : s.parser.position ≤ p.file.prefixBytes.length + 1) (ready : Ready p s) (fit : s.facts.Fits args stores)
    (accepted : (scan r p fuel (Cursor.state s)).control.position ≠ 0) :
    ∃ final rows checks, Walk p (MainPhysical.OperandInputs r p) s final rows checks ∧
      Cursor.state final = scan r p fuel (Cursor.state s) := by
  obtain ⟨final, rows, checks, path, output, _⟩ := recoverWith (invariant := fun _ => True) file entry
    (fun cursor first bound ready _ => readers cursor first bound ready) (fun _ _ => True.intro) fuel first bound ready fit True.intro accepted
  exact ⟨final, rows, checks, path, output⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
