module

public import Silver.ScalarProcedureCallNativeArguments
public import Silver.ScalarCallProcedureExecution
public import Silver.ApplicationPackageProcedureFlow

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages ProcedureCall

theorem RowsAt.scan {s read id after first last b order entries finish}
    (r : RowsAt s read id after first last b order entries finish) : finish.result.scan = b.result.scan := by
  induction r with
  | done => rfl
  | next _ _ ih => simpa only [Frame.install] using ih

private theorem row_effect {c : Invocation} {read scan next i allSlots rows}
    (step : c.site.checkRow read c.id c.after allSlots rows scan i = some next) :
    next = if (rows i).object.isSome then c.site.updateWritable c.id c.after i (rows i) scan else scan := by
  unfold Site.checkRow at step
  dsimp only at step
  split at step
  · cases step
  · split at step
    · rename_i object
      rw [ite_eq_left object]
      split at step
      · cases step
      · split at step
        · cases step
        · exact (Option.some.inj step).symm
    · rename_i input
      rw [ite_eq_right input]
      exact (Option.some.inj step).symm

theorem updated_flow {c : Invocation} {scan i row}
    (count : scan.scan.count = c.site.ctx.scalarNames.length)
    (meaning : ProcedureTargetMeaning c.site.ctx c.site.before.scan.facts (c.parameter i) row.target) :
    let out := c.site.updateWritable c.id c.after i row scan
    out.scan.count = scan.scan.count ∧
      c.site.ctx.flow out.scan.facts = (procedureTargetIdentity c.site.ctx row.target).after (c.semantic i).domain
        (c.site.ctx.flow scan.scan.facts) := by
  have next := meaning.changed scan.scan count
  unfold Site.updateWritable
  dsimp only
  by_cases scalar : row.target.scalar = 0
  · simp only [scalar, ne_eq, not_true_eq_false, ↓reduceIte]
    refine ⟨rfl, ?_⟩
    simpa only [procedureWritableUpdate, scalar, ↓reduceIte, Invocation.semantic, Invocation.parameter, Invocation.head] using next
  · simp only [scalar, ne_eq, not_false_eq_true, ↓reduceIte]
    exact ⟨ActiveFlow.replace_count .., by simpa only [procedureWritableUpdate, scalar, ↓reduceIte, Invocation.semantic, Invocation.parameter, Invocation.head] using next⟩

theorem ArgumentsAt.updated {file bodies c rows order inputs outputs read allSlots checked scan}
    (args : ArgumentsAt file bodies c rows order inputs outputs)
    (count : scan.scan.count = c.site.ctx.scalarNames.length)
    (finished : c.site.checkRows read c.id c.after allSlots rows scan order = some checked) :
    checked.scan.count = scan.scan.count ∧
      c.site.ctx.flow checked.scan.facts = ScalarProcedures.afterTargets (ScalarProcedures.outputTypes (order.map c.semantic))
        outputs (c.site.ctx.flow scan.scan.facts) := by
  induction args generalizing scan with
  | nil =>
    cases Option.some.inj finished
    exact ⟨rfl, rfl⟩
  | @cons i rest a t argv out entry _ ih =>
    change (c.site.checkRow read c.id c.after allSlots rows scan i).bind _ = some checked at finished
    obtain ⟨mid, checkedRow, later⟩ := Option.bind_eq_some_iff.mp finished
    have update := row_effect (c := c) checkedRow
    cases entry with
    | expression mode hidden _ _ _ =>
      rw [hidden] at update
      change mid = scan at update
      subst mid
      have remaining := ih count later
      refine ⟨remaining.1, ?_⟩
      have form : (c.semantic i).mode = .input := congrArg ProcedureBindings.modeModel mode
      have restTypes : ScalarProcedures.outputTypes (c.semantic i :: rest.map c.semantic) =
          ScalarProcedures.outputTypes (rest.map c.semantic) := by
        cases headEq : c.semantic i with | mk m d => simp_all [ScalarProcedures.outputTypes]
      simpa only [List.map_cons, restTypes, Option.toList, List.nil_append] using remaining.2
    | output mode object meaning =>
      rw [ite_eq_left object.present] at update
      obtain ⟨countMid, explicit⟩ := updated_flow (c := c) count meaning
      rw [← update] at countMid explicit
      obtain ⟨size, flow⟩ := ih (countMid.trans count) later
      have form : (c.semantic i).mode = .output := congrArg ProcedureBindings.modeModel mode
      have restTypes : ScalarProcedures.outputTypes (c.semantic i :: rest.map c.semantic) =
          (c.semantic i).domain :: ScalarProcedures.outputTypes (rest.map c.semantic) := by
        cases headEq : c.semantic i with | mk m d => simp_all [ScalarProcedures.outputTypes]
      exact ⟨size.trans countMid, by simpa only [List.map_cons, restTypes, Option.toList, List.cons_append,
        List.nil_append, ScalarProcedures.afterTargets, explicit] using flow⟩
    | inputOutput mode object meaning =>
      rw [ite_eq_left object.present] at update
      obtain ⟨countMid, explicit⟩ := updated_flow (c := c) count meaning
      rw [← update] at countMid explicit
      obtain ⟨size, flow⟩ := ih (countMid.trans count) later
      have form : (c.semantic i).mode = .inputOutput := congrArg ProcedureBindings.modeModel mode
      have restTypes : ScalarProcedures.outputTypes (c.semantic i :: rest.map c.semantic) =
          (c.semantic i).domain :: ScalarProcedures.outputTypes (rest.map c.semantic) := by
        cases headEq : c.semantic i with | mk m d => simp_all [ScalarProcedures.outputTypes]
      exact ⟨size.trans countMid, by simpa only [List.map_cons, restTypes, Option.toList, List.cons_append,
        List.nil_append, ScalarProcedures.afterTargets, explicit] using flow⟩

theorem CallAt.explicit_flow {file static c read start parsed entries checked result} {p : ProcedureCall.Payload}
    (actuals : ArgumentsAt file static c parsed.rows c.slots p.inputs p.outputs)
    (signature : p.signature = semanticSignature c.site.catalog c.site.locals c.head c.site.ctx.arrayTypes)
    (source : CallAt c read start parsed entries checked result)
    (count : c.site.before.scan.count = c.site.ctx.scalarNames.length) :
    checked.scan.count = c.site.ctx.scalarNames.length ∧
      c.site.ctx.flow checked.scan.facts = p.afterLocal (c.site.ctx.flow c.site.before.scan.facts) := by
  have incoming : parsed.result.scan = c.site.before.scan := by
    rw [source.traversal.scan]
    cases source.opening <;> rfl
  have actual := actuals.updated (incoming ▸ count) source.guardFold
  rw [incoming] at actual
  refine ⟨actual.1.trans count, ?_⟩
  unfold Payload.afterLocal Payload.outputTypes
  rw [signature]
  exact actual.2

def Invocation.resetSlots (c : Invocation) (parsed : Frame) :=
  ApplicationPackageCalls.resetSlots ApplicationPackageCalls.modelCalls c.site.text.bytes c.site.ctx
    c.site.catalog.library parsed.writes ((List.range c.site.catalog.library.states.length).map (· + 1))

private theorem reset_source (c : Site) (bits : StateSet) (result : ApplicationCall) (state : Nat) :
    (ApplicationPackageCalls.resetState ApplicationPackageCalls.modelCalls c.text.bytes c.ctx c.catalog.library bits result state).result =
      c.resetState bits result.result state := by
  unfold ApplicationPackageCalls.resetState Site.resetState
  dsimp only
  by_cases good : bits.get state = true
  · by_cases visible : ApplicationPackageEffects.visibleState ApplicationPackageEffects.modelCalls c.text.bytes c.ctx c.catalog.library state = true
    · cases kind : (c.catalog.library.stateAt state).kind <;>
        simp [ApplicationPackageCalls.modelCalls, good, visible, ApplicationPackageCalls.replaceScalar] <;>
        simp_all [ActiveFlow.replace]
    · simp [ApplicationPackageCalls.modelCalls, good, visible]
  · simp [ApplicationPackageCalls.modelCalls, good]

private theorem reset_fold (c : Site) (bits : StateSet) (indices : List Nat) (result : ApplicationCall) :
    (indices.foldl (ApplicationPackageCalls.resetState ApplicationPackageCalls.modelCalls c.text.bytes c.ctx c.catalog.library bits) result).result =
      indices.foldl (c.resetState bits) result.result := by
  induction indices generalizing result with
  | nil => rfl
  | cons state more ih => rw [List.foldl_cons, List.foldl_cons, ih, reset_source]

private theorem reset_afterFlow (c : Invocation) (names : ScalarExpression.Environment) (slots : List Nat)
    (flow : Flow) :
    ApplicationPackageCalls.resetSlotsFlow names slots (c.afterFlow flow) =
      c.afterFlow (ApplicationPackageCalls.resetSlotsFlow names slots flow) := by
  induction slots generalizing flow with
  | nil => rfl
  | cons slot more ih => exact ih (ApplicationPackageCalls.resetSlotFlow names flow slot)

theorem Invocation.applyEffects_flow (c : Invocation) (checked : ApplicationScan) :
    c.site.ctx.flow (c.applyEffects checked).scan.facts = c.afterFlow (c.site.ctx.flow checked.scan.facts) := by
  simp only [Invocation.applyEffects, ProcedureEffects.CallTransfer.fields]
  rfl

theorem Invocation.applyEffects_callees (c : Invocation) (checked : ApplicationScan) :
    (c.applyEffects checked).directCallees = checked.directCallees := rfl

theorem library_reset {c : Invocation} {parsed checked} {id}
    (selected : c.id = .libraryProcedure id) (body : c.site.ctx.elaborating = false)
    (capacity : c.site.ctx.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (count : checked.scan.count = c.site.ctx.scalarNames.length) :
    c.site.ctx.flow (c.finish parsed checked).scan.facts =
      c.afterFlow (ApplicationPackageCalls.resetSlotsFlow c.site.ctx.scalarNames (c.resetSlots parsed)
        (c.site.ctx.flow checked.scan.facts)) := by
  rw [← reset_afterFlow]
  let info := c.site.catalog.library
  let initial : ApplicationCall := {result := {c.applyEffects checked with
    reads := stateUnion checked.reads (c.id.hiddenReads info)
    writes := stateUnion checked.writes parsed.writes
    directCallees := checked.directCallees.set (id - 1) true}}
  let indices := (List.range info.states.length).map (· + 1)
  have meaning := (ApplicationPackageCalls.reset_fold_flow (text := c.site.text.bytes) (context := c.site.ctx)
    (info := info) (writes := parsed.writes) indices initial body capacity count).2
  rw [reset_fold] at meaning
  have range : List.range' 1 info.states.length = indices := by
    rw [List.range'_eq_map_range]
    unfold indices
    congr 1
    funext i
    omega
  unfold Invocation.finish
  dsimp only
  rw [selected, range]
  change c.site.ctx.flow ((indices.foldl (c.site.resetState parsed.writes) _).scan.facts) = _
  simpa only [initial, selected, Identity.hiddenReads, info, indices, Invocation.resetSlots,
    Invocation.applyEffects_flow, Invocation.applyEffects_callees] using meaning

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
