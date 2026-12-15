module

public import Silver.StaticTaskInspectChecks
public import Silver.ApplicationAdmissionBudget
public import Silver.StaticTaskNativeSource
public import Silver.StaticTaskAccepted

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
open Compose PackageBindings ApplicationUnits ApplicationPackageNames ApplicationPackageDeclarations
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The header in Inspect_Tasks has no ordinary-export loop. Exactly its
guarded declarations and frame update precede the direct protected call. -/
def specEntry (text : Source) (info : Metadata) : SpecificationStart :=
  let first := skipAt text (packageWord text 1 "package")
  let last := nameAfter text first
  if !packageNameAllowed text ⟨first, last⟩ then .returned (rejectedSpecification info) else
  let info := {info with nameFirst := first, nameAfter := last}
  let p := sparkPragmaAfter text (tokenAfter text last (.word "is"))
  let frame := {Compose.initialState with position := p, packageFirst := first, packageAfter := last}
  if p = 0 then .returned ⟨info, frame⟩ else .loop ⟨info, frame, ⟨first, last⟩⟩

theorem spec_entry (reader : BooleanElaboration.Native.Reader) (text : Source) (info : Metadata) :
    specEntry text info = specificationStart (modelSpecificationCalls reader) text info := rfl

/-- Include the guards around the actual worker loop, including the branch
where a supplied declaration array has zero active rows. -/
def readWorkers (text : Source) (start : Nat) (info : Metadata) (ds : List NameSpan) :
    List Reader.Worker :=
  if ds.isEmpty || info.completed != info.protectedRoutineCount ||
      info.routines.length != info.protectedRoutineCount ||
      info.states.length != info.protectedStateCount then []
  else (StaticTasks.Native.loop.run text info ds start).getD []

theorem read_workers (text : Source) (start : Nat) (info : Metadata) (ds : List NameSpan) :
    readWorkers text start info ds = Reader.completions text start info ds := by
  unfold readWorkers Reader.completions
  rw [StaticTasks.Native.run_eq]

variable {ctx : Context} {sources : Bundle}

/-- Lift the same selected invocation to the full original compiler and
both task suffix functions. Inputs include malformed layouts. -/
theorem correspondence (ctx : Context) (sources : Bundle) (bounded : sources.Representable) :
    Silver.Source.lex Silver.Source.outputProfileSpec = some Silver.Source.outputSpecTokens ∧
    Silver.Source.lex Silver.Source.outputProfileBody = some Silver.Source.outputBodyTokens ∧
    Checked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens ∧
    Silver.Source.lex Silver.Source.staticTasksSpec = some (StaticTasks.Native.specification 2) ∧
    Silver.Source.lex Silver.Source.staticTasksBody = some (StaticTasks.Native.implementation 2
      StaticTasks.Native.declaration StaticTasks.Native.lookup StaticTasks.Native.loop) ∧
    (∀ d : Declared ctx sources,
      StaticTasks.Native.declaration.eval (sources.prefix .packageSpecification) d.spec.exports.position d.spec.info =
        d.names ∧
      bodyEntry (sources.prefix .packageBody) (sources.units .packageBody).first d.spec.exports d.spec.info =
        ApplicationPackageBodies.startUnit d.calls (sources.prefix .packageBody) d.spec.exports d.spec.info) ∧
    (∀ p : Completed ctx sources, readWorkers (sources.prefix .packageBody)
      p.result.globals.position p.result.info p.d.names = p.workers) ∧
    run ctx sources bounded = inspect ctx sources bounded :=
  ⟨Silver.Source.outputSpecTokens_correct, Silver.Source.outputBodyTokens_correct, actual,
    StaticTasks.Native.specification_checked, StaticTasks.Native.implementation_checked,
    fun d => ⟨StaticTasks.Native.declared_eq .., d.entry_eq⟩, fun _ => read_workers ..,
    run_eq ..⟩

/-- The sole statement must consume the null keyword and its semicolon.
The closing name and last semicolon are followed only by trivia. -/
def NullMain (text : Source) (start : Nat) (unitName name : NameSpan) : Prop :=
  let first := skipAt text (tokenAfter text start (.word "with"))
  let last := nameAfter text first
  let entry := skipAt text (tokenAfter text (tokenAfter text last (.symbol ";")) (.word "procedure"))
  let after := tokenAfter text entry (.word "main")
  let p := sparkPragmaAfter text (tokenAfter text after (.word "is"))
  let next := tokenAfter text (tokenAfter text (tokenAfter text p (.word "begin")) (.word "null")) (.symbol ";")
  let done := tokenAfter text (tokenAfter text (tokenAfter text next (.word "end")) (.word "main")) (.symbol ";")
  sameName (metadataText text) ⟨first, last⟩ unitName = true ∧
    name = ⟨entry, after⟩ ∧ next ≠ 0 ∧ skipAt text done = text.length + 1

private theorem null_consumed {text next}
    (ok : skipAt text (tokenAfter text (tokenAfter text (tokenAfter text next (.word "end"))
      (.word "main")) (.symbol ";")) = text.length + 1) : next ≠ 0 := by
  intro zero
  subst next
  change 0 = text.length + 1 at ok
  omega

private theorem selected_null {agreed : Bool} {complete : Prop} [Decidable complete]
    {span name : NameSpan}
    (selected : (if !agreed then {} else if complete then span else {}) = name)
    (live : name ≠ {}) : agreed = true ∧ name = span ∧ complete := by
  cases agreed with
  | false => exact (live selected.symm).elim
  | true =>
    by_cases h : complete
    · simp [h] at selected
      exact ⟨rfl, selected.symm, h⟩
    · simp [h] at selected
      exact (live selected.symm).elim

theorem main_source {text start unitName name} (selected : taskMain text start unitName = name)
    (live : name ≠ {}) : NullMain text start unitName name := by
  simp only [taskMain, Main.eval, mainBody, Lexeme.token, takeAll, List.foldl_cons,
    List.foldl_nil] at selected
  obtain ⟨agreed, exactName, done⟩ := selected_null selected live
  exact ⟨agreed, exactName, null_consumed done, done⟩

/-- Review #543 F3. No ordinary wrapper, getter or output prefix can
execute here. All active operation rows belong to this singleton and every
row has a worker calling it without arguments. No schedule can produce a
visit with an output value or external event. -/
structure Exclusion (a : Inventory ctx sources) : Prop where
  main : NullMain (sources.pool.take sources.used) (sources.units .mainBody).first
    ⟨a.original.completed.info.nameFirst, a.original.completed.info.nameAfter⟩ a.original.mainName
  noExports : a.original.finalInfo.exports = []
  noMainCall : a.original.finalInfo.mainDirectCallees = emptyRoutineSet ∧
    a.original.finalInfo.mainAcquiresProtected = false
  noWrapper : a.original.finalInfo.routines.length = a.original.finalInfo.protectedRoutineCount
  procedures : ∀ id, 0 < id → id ≤ a.original.finalInfo.routines.length →
    (a.original.finalInfo.routineAt id).kind = .procedure ∧
    (a.original.finalInfo.routineAt id).count = 0 ∧
    (a.original.finalInfo.routineAt id).directCallees = emptyRoutineSet ∧
    (a.original.finalInfo.routineAt id).acquiresProtected = false
  callers : ∀ caller id, Tool.Edge a.reading caller id →
    ∃ i, caller = .worker i ∧ (a.worker i).target = id
  visits : ∀ (world : ScalarProcedures.World), world.Fits → ∀ schedule visits final,
    StaticTasks.Prefix a.reading.program world a.reading.program.initial schedule visits final →
    ∀ visit ∈ visits, visit.result.returned.outputs = [] ∧ visit.result.returned.events = []

theorem exclusion (a : Inventory ctx sources) : Exclusion a := by
  have main := a.main
  simp only [hasMainDeclaration, validName, Bool.and_eq_true, decide_eq_true_eq] at main
  have positive : 0 < a.original.mainName.first := main.1.1.1.2.2.2.1
  have live : a.original.mainName ≠ {} := by
    intro empty
    rw [empty] at positive
    exact Nat.lt_irrefl 0 positive
  refine ⟨main_source rfl live, a.original.declarations.exports.trans a.original.noExports,
    (Tool.main_empty a.original).2, Tool.all_protected a.original, ?_, ?_, ?_⟩
  · intro id nonzero active
    have bound : id ≤ a.original.completed.info.protectedRoutineCount :=
      Nat.le_trans active (Nat.le_of_eq (Tool.all_protected a.original))
    obtain ⟨i, found⟩ := targeted_all a.called id nonzero bound
    have resolved := a.resolved i
    change (a.worker i).target = id at found
    refine ⟨?_, ?_, Tool.isolated a.original nonzero bound⟩
    · rw [← found]
      exact resolved.kind
    · rw [← found]
      exact resolved.arity
  · intro caller id edge
    exact Tool.edges.mp edge
  · intro world permitted schedule visits final trace
    exact (a.reading.safe.prefixes world permitted schedule visits final trace).2.2.1

/-- The budget loop starts the lexical scanner anew on each original
unit. It passes the remaining allowance through both unit boundaries. -/
def originalBudget (calls : ApplicationAdmission.Calls) (specification body main : Source)
    (remaining : Nat) : Option Nat :=
  let first := calls.chargeUnit specification remaining
  if first.accepted then
    let second := calls.chargeUnit body first.remaining
    if second.accepted then
      let third := calls.chargeUnit main second.remaining
      if third.accepted then some third.remaining else none
    else none
  else none

theorem original_charges (calls : ApplicationAdmission.Calls) (specification body main : Source)
    (remaining : Nat) :
    ApplicationAdmission.chargeUnits calls (pack specification body main)
      ApplicationAdmission.originalKinds remaining =
    originalBudget calls specification body main remaining := by
  rw [ApplicationAdmission.chargeUnits_three, pack_specification, pack_body, pack_main] <;> rfl

private theorem packed_prefixes (specification body main : Source) :
    (pack specification body main).prefix .packageSpecification = specification ∧
    (pack specification body main).prefix .packageBody = specification ++ body := by
  let pad := List.replicate (maxSourceLength -
    (specification.length + body.length + main.length)) 0
  constructor
  · change (specification ++ body ++ main ++ pad).take (specification.length + 1 - 1) = _
    rw [Nat.add_sub_cancel, List.append_assoc, List.append_assoc, List.take_append_length]
  · change (specification ++ body ++ main ++ pad).take (specification.length + body.length + 1 - 1) = _
    rw [Nat.add_sub_cancel, List.append_assoc]
    simpa only [List.length_append] using
      (List.take_append_length (l₁ := specification ++ body) (l₂ := main ++ pad))

/-- No intervening bytes, rewritten unit, fabricated package footer or
separate invocation of the terminating application reader. The equations
hold even on rejection. An accepted run supplies the exclusion and every
obligation of this very inventory. -/
theorem original_units (ctx : Context) (specification body main : Source)
    (fits : Fits specification body main) :
    let s := pack specification body main
    let bounded := (pack_valid fits).1
    let calls := ctx.callbacks s bounded
    Checked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens ∧
    s.pool.take s.used = specification ++ body ++ main ∧
    s.prefix .packageSpecification = specification ∧
    s.prefix .packageBody = specification ++ body ∧
    (s.units .packageBody).first = specification.length + 1 ∧
    (s.units .mainBody).first = specification.length + body.length + 1 ∧
    ApplicationAdmission.chargeUnits calls s ApplicationAdmission.originalKinds maxConcatenations =
      originalBudget calls specification body main maxConcatenations ∧
    run ctx s bounded = inspect ctx s bounded ∧
    ∀ a : Inventory ctx s, run ctx s bounded = some a →
      Exclusion a ∧
      (run ctx s bounded).map (fun inv => inv.reading.analysis) =
        some {accepted := true, packageInfo := a.original.finalInfo} ∧
      ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Finished
        (Tool.inventory a.reading a.reading.checks (Tool.duties a.reading)) ∧
      (∀ check ∈ a.reading.checks, check.Valid) ∧
      ∀ d, Tool.Required a.reading d → d ∈ Tool.duties a.reading ∧ d.Valid a.reading := by
  dsimp only
  obtain ⟨spec, impl⟩ := packed_prefixes specification body main
  refine ⟨actual, pack_originals .., spec, impl, rfl, rfl, original_charges .., run_eq .., ?_⟩
  intro a success
  rw [run_eq] at success ⊢
  exact ⟨exclusion a, a.admitted success⟩

end Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
