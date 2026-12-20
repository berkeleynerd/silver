import Silver.FirstDispatch
import Silver.ScalarClosedRoutineNativeFrame

namespace Silver.Dispatch713
open Compose Gaps ScalarFunctions ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed ReportMatch Entry705

def formal (f : Span) (bounds : Integer.Interval) : ProcedureBindings.Formal :=
  ⟨f.first, f.first + f.count, .integer, bounds, .inputOutput, 0⟩

def binding (f : Span) (bounds : Integer.Interval) : ScalarExpression.Binding :=
  ⟨f.first, f.first + f.count, bounds, false, bounds, true, 0, 0⟩

attribute [local irreducible] fixedAfter

theorem integerMark {k tail rows} (h : Layout k tail rows) (s : ParserState) :
    (formalTypeAt (natBytes (bytes tail rows)) s (cursor rows 28)).kind = .integer := by
  let t := natBytes (bytes tail rows)
  let pos := cursor rows 28
  have small : fixedAfter t pos "small" true ≠ 0 :=
    fun zero => Nat.succ_ne_zero _ ((fixed h (i := 28) (s := "small")
      (word := true) rfl (by decide)).symm.trans zero)
  have other : fixedAfter t (skipAt t pos) "boolean" true = 0 := by
    apply Decidable.byContradiction
    intro read
    have first := Installation.leading read (by decide)
    rw [show skipAt t (skipAt t pos) = skipAt t pos from QualifiedNames.skip_idempotent ..] at first
    exact (by decide : ("small".toList[0]).toNat ≠ ("boolean".toList[0]).toNat)
      ((Installation.leading small (by decide)).symm.trans first)
  change (formalTypeAt t s pos).kind = _
  dsimp only [formalTypeAt, functionTypeAt]
  simp only [other, true_or, ↓reduceIte]
  split <;> first | rfl | split <;> rfl

attribute [local irreducible] formalTypeAt

theorem singleParameter {k tail rows} (h : Layout k tail rows) {s : ParserState} {args}
    (start : s.position = cursor rows 24) {f : Span} (mark : (marks 0 rows)[24]? = some f)
    (ok : (procedureParametersAt (natBytes (bytes tail rows)) s args).position ≠ 0) :
    let t := natBytes (bytes tail rows)
    let params := procedureParametersAt t s args
    params.position = cursor rows 30 ∧ params.scalarNames = s.scalarNames ∧
      params.firstProcedureParameter = s.firstProcedureParameter ∧
      params.procedures = ProcedureBindings.appendFormal s.procedures
        (formal f (formalTypeAt t s (cursor rows 28)).bounds) := by
  obtain ⟨first, last, width⟩ := Gaps.name h (Defining.slots k).2.2.2.1
    (by cases k <;> decide) (by cases k <;> decide) mark
  have colon := fixed h (i := 25) (s := ":") (word := false) rfl (by decide)
  have inp := fixed h (i := 26) (s := "in") (word := true) rfl (by decide)
  have out := fixed h (i := 27) (s := "out") (word := true) rfl (by decide)
  have close := fixed h (i := 29) (s := ")") (word := false) rfl (by decide)
  have pos (i) : cursor rows i ≠ 0 := Nat.succ_ne_zero _
  let t := natBytes (bytes tail rows)
  change fixedAfter (natBytes (bytes tail rows)) (cursor rows 25) ":" false = cursor rows 26 at colon
  change fixedAfter (natBytes (bytes tail rows)) (cursor rows 26) "in" true = cursor rows 27 at inp
  change fixedAfter (natBytes (bytes tail rows)) (cursor rows 27) "out" true = cursor rows 28 at out
  change fixedAfter (natBytes (bytes tail rows)) (cursor rows 29) ")" false = cursor rows 30 at close
  change nameAfter (natBytes (bytes tail rows)) f.first = cursor rows 25 at last
  change cursor rows 25 = f.first + f.count at width
  let next := procedureParameterStep t s args
  rw [procedureParametersAt, procedureParametersModel] at ok
  have accepted : next.state.position ≠ 0 := by
    intro zero
    rw [ite_eq_left zero] at ok
    exact ok rfl
  have step : next.closed = true ∧ next.state.position = cursor rows 30 ∧
      next.state.scalarNames = s.scalarNames ∧ next.state.firstProcedureParameter = s.firstProcedureParameter ∧
      next.state.procedures = ProcedureBindings.appendFormal s.procedures
        (formal f (formalTypeAt t s (cursor rows 28)).bounds) := by
    dsimp only [next, t, procedureParameterStep] at accepted ⊢
    simp only [start, first, last, colon, inp, ite_eq_right (pos 27), out, ite_eq_left (pos 28),
      ite_eq_right (pos 28)] at accepted ⊢
    rcases Installation.type_end h s with absent | found
    · simp [absent, invalidState] at accepted
    simp only [found, close, ite_eq_left (pos 30)] at accepted ⊢
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i guard
      rw [ite_eq_right guard]
      have scalar : (formalTypeAt (natBytes (bytes tail rows)) s (cursor rows 28)).typeId = 0 := by
        apply Decidable.byContradiction
        intro bad
        exact guard (.inr (.inr (.inr (.inr (.inr ⟨bad, by decide⟩)))))
      simp only [integerMark h s, scalar, formal, ← width]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  dsimp only
  rw [procedureParametersAt, procedureParametersModel, ite_eq_right accepted, ite_eq_left step.1]
  exact step.2

structure Header (rows : Rows) (f : Span) (bounds : Integer.Interval) (s : ParserState) : Prop where
  position : s.position = cursor rows 31
  scalars : s.scalarNames = []
  first : s.firstProcedureParameter = 1
  pool : s.procedures = ProcedureBindings.appendFormal {} (formal f bounds)

theorem atHeader {k tail rows} (h : Layout k tail rows) {s : ParserState} {args}
    (start : s.position = cursor rows 21) (empty : s.procedures = {})
    (ok : (procedureHeaderParameters (natBytes (bytes tail rows)) s args).position ≠ 0) :
    let t := natBytes (bytes tail rows)
    ∃ f bounds, (marks 0 rows)[24]? = some f ∧ Header rows f bounds (procedureHeaderFrame t s args) := by
  let t := natBytes (bytes tail rows)
  let init := procedureHeaderInitial t s
  obtain ⟨p, hp, _⟩ := Defining.procedure_occurrence (parsed h)
  obtain ⟨f, hf, _⟩ := Defining.formal_occurrence (parsed h)
  have opening := (Installation.header h start hp).2.2
  have opened : procedureHeaderOpen t s ≠ 0 := by rw [opening]; exact Nat.succ_ne_zero _
  have atName : init.position = cursor rows 24 := by
    change (if procedureHeaderOpen t s = 0 then procedureNameAfter t s else procedureHeaderOpen t s) = _
    rw [ite_eq_right opened, opening]
  have ordinal : init.firstProcedureParameter = 1 := by
    change (if procedureHeaderOpen t s = 0 then 0 else s.procedures.parameters.length + 1) = _
    rw [ite_eq_right opened, empty]
    rfl
  have params : procedureHeaderParameters t s args = procedureParametersAt t init args := ite_eq_right opened
  rw [params] at ok
  obtain ⟨endAt, names, first, pool⟩ := singleParameter h atName hf ok
  refine ⟨f, (formalTypeAt t init (cursor rows 28)).bounds, hf, ?_⟩
  change Header rows f _ (procedureHeaderFrame t s args)
  rw [procedureHeaderFrame, params]
  constructor
  · change fixedAfter t (procedureParametersAt t init args).position "is" true = _
    rw [endAt]
    exact fixed h (i := 30) (s := "is") (word := true) rfl (by decide)
  · exact names
  · exact first.trans ordinal
  · exact pool.trans (congrArg (fun m => ProcedureBindings.appendFormal m _) (show init.procedures = {} from empty))

theorem Header.bound {rows f bounds s final} (h : Header rows f bounds s)
    (read : ProcedureInputFramesAt s (procedureFormalStart s) final) :
    final.position = cursor rows 31 ∧ final.scalarNames = [binding f bounds] ∧
      final.firstProcedureParameter = 1 ∧ final.procedures = s.procedures := by
  let added : ParserState := {s with scalarNames := [binding f bounds]}
  have pos : s.position ≠ 0 := h.position ▸ Nat.succ_ne_zero _
  have start : procedureFormalStart s = 1 := by rw [procedureFormalStart, h.first]; rfl
  have item : ProcedureBindings.parameter s.procedures 1 = formal f bounds := by rw [h.pool]; rfl
  have length : s.procedures.parameters.length = 1 := by rw [h.pool]; rfl
  have put : appendProcedureParameter s (ProcedureBindings.parameter s.procedures 1) = added := by
    simp only [item, appendProcedureParameter, formal, h.scalars]
    rfl
  have single : ProcedureInputFramesAt s (procedureFormalStart s) added := by
    rw [start]
    refine .next pos (by rw [length]; decide) (by rw [item]; exact (by decide : ProcedureBindings.Mode.inputOutput ≠ .output)) ?_ ?_ ?_
    · rw [put]; exact pos
    · rw [put]
      change s.procedures.parameters.length + 1 - 2 < s.procedures.parameters.length + 1 - 1
      rw [length]; decide
    · rw [put]
      exact .done pos (by change s.procedures.parameters.length < 2; rw [length]; decide)
  rw [read.complete.symm.trans single.complete]
  exact ⟨h.position, rfl, h.first, rfl⟩

theorem noOutput {file frame count catalog bodies lengths rows final f bounds}
    (out : OutputPrefix.SourceAt file frame count catalog bodies lengths [formal f bounds] frame rows final) :
    final = frame := by
  cases out with
  | skip _ _ rest => cases rest; rfl
  | output _ mode => exact False.elim ((by decide : ProcedureBindings.Mode.inputOutput ≠ .output) mode)

structure BodyContext (f : Span) (bounds : Integer.Interval) (ctx : Predicate.ParseContext) : Prop where
  scalars : ctx.scalarNames = [binding f bounds]
  texts : ctx.names = []
  mask : ctx.maskFirst = 0

/-- The closed routine starts at the first IF. There are no locals, the
    in-out formal receives an input cell and there is no out-only prefix. -/
theorem bodyEntry {k tail rows} (h : Layout k tail rows)
    {d : Ordinary.LocalProcedure} {outer args prior earlier frame lengths after f bounds}
    (original : d.file.prefixBytes = natBytes (bytes tail rows))
    (source : Ordinary.ProcedureAt d outer args prior earlier frame lengths after)
    (header : Header rows f bounds frame) :
    d.ready = d.inputStart ∧ d.ready.position = cursor rows 32 ∧ BodyContext f bounds d.context := by
  have beginAt : fixedAfter d.file.prefixBytes (cursor rows 31) "begin" true = cursor rows 32 := by
    rw [original]
    exact fixed h (i := 31) (s := "begin") (word := true) rfl (by decide)
  have nonzero : fixedAfter d.file.prefixBytes frame.position "begin" true ≠ 0 := by
    rw [header.position, beginAt]
    exact Nat.succ_ne_zero _
  have locals : d.locals.control = frame := by
    have read := source.declarations
    dsimp only at read
    rw [readStoredObjects, ite_eq_right (fixedAfter_nonzero nonzero), ite_eq_left nonzero] at read
    exact congrArg StoredBlock.control (Option.some.inj read).symm
  have input := source.parameters
  rw [locals] at input
  obtain ⟨atBegin, names, first, pool⟩ := header.bound input
  have pos : d.inputStart.position = cursor rows 32 := by
    change fixedAfter d.file.prefixBytes d.bound.position "begin" true = _
    rw [atBegin, beginAt]
  have window : OutputPrefix.formalWindow d.inputStart = [formal f bounds] := by
    change OutputPrefix.formalWindow d.bound = _
    rw [OutputPrefix.formalWindow, procedureFormalStart, first, pool, header.pool]
    rfl
  have outputs := source.outputs
  rw [window] at outputs
  have ready := noOutput outputs
  refine ⟨ready, (congrArg ParserState.position ready).trans pos, ?_, source.statementFrame.names, rfl⟩
  change ScalarExpression.bodyEnvironment d.ready.scalarNames = _
  rw [ready, show d.inputStart.scalarNames = d.bound.scalarNames from rfl, names]
  rfl

end Silver.Dispatch713
