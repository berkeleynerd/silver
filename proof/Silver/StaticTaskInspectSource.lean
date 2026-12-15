module

public import Silver.StaticTaskInspectNative
public import Silver.ApplicationAdmissionBudget
public import Silver.StaticTaskNativeSource
public import Silver.StaticTaskAccepted
public import Silver.ComposeBooleanDeclarationSource
public import Silver.OutputBodyCertificate
public import Silver.OutputSpecCertificate
import all Init.Data.Repr

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
open Compose PackageBindings ApplicationUnits ApplicationPackageNames ApplicationPackageDeclarations
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open Silver.SourceBridge (expectedTokens functionHeader)
open Silver.Compose.BooleanDeclarationNative.SourceChecks (ordinaryFunction)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def signature : List String :=
  expectedTokens "(Sources : Units.Bundle) return Task_Inventory"

def contract : List String :=
  expectedTokens "(Sources : Silver_Application_Units.Bundle) return Task_Inventory with Global => null," ++
  expectedTokens "Post => (if Inspect_Tasks'Result.Workers.Count > 0 then Silver_Application_Units.Valid (Sources)" ++
  expectedTokens "and then Inspect_Tasks'Result.Package_Info.Units = Sources.Units" ++
  expectedTokens "and then Silver_Package_Bindings.Complete_Metadata" ++
  expectedTokens "(Sources.Pool (1 .. Sources.Used), Inspect_Tasks'Result.Package_Info)" ++
  expectedTokens "and then Silver_Package_Bindings.Has_Main_Declaration" ++
  expectedTokens "(Sources.Pool (1 .. Sources.Used), Inspect_Tasks'Result.Package_Info)" ++
  expectedTokens "and then (for all I in 1 .. Inspect_Tasks'Result.Workers.Count =>" ++
  expectedTokens "Inspect_Tasks'Result.Workers.Items (I).Target in" ++
  expectedTokens "1 .. Inspect_Tasks'Result.Package_Info.Protected_Routine_Count))"

def resultType : List String :=
  expectedTokens "record Workers : Silver_Static_Tasks.Topology := Silver_Static_Tasks.Empty;" ++
  expectedTokens "Package_Info : Silver_Package_Bindings.Metadata := Silver_Package_Bindings.Empty_Metadata; end record"

def reject (condition : List String) : List String :=
  ["if"] ++ condition ++ ["then", "return", "no_tasks", ";", "end", "if", ";"]

def frameGuard (text : String) : List String :=
  reject (expectedTokens "Frame.Position = 0 or else not Valid_State (" ++ [text, ",", "frame", ")"])

def requireFrame := reject (expectedTokens "Frame.Position = 0")

def requireRows (name : String) := reject [name, ".", "count", "=", "0"]

def metadataGuard := expectedTokens "not Packages.Complete_Metadata (Text, Info)"

/-- The renderer follows the command boundaries of the continuation
interpreter. In particular each failed call returns immediately, including
each charge and both partial in-out updates of Frame and Info. -/
def Command.render : {i j : Phase} → Command i j → List String
  | _, _, .charge =>
    expectedTokens "Info : Packages.Metadata := Packages.Empty_Metadata; Frame : Parser_State;" ++
    expectedTokens "Declared, Workers : Silver_Static_Tasks.Topology;" ++
    expectedTokens "Remaining : Concatenation_Count := Max_Concatenations; Charged : Boolean; begin" ++
    reject (expectedTokens "not Units.Valid (Sources) or else not Allowed_Source (Sources.Pool (1 .. Sources.Used))") ++
    expectedTokens "for Unit in Units.Unit_Kind loop" ++
    expectedTokens "Charge_Unit (Normalized (Units.Unit_Source (Sources, Unit)), Remaining, Charged);" ++
    reject ["not", "charged"] ++ expectedTokens "end loop; Info.Units := Sources.Units;"
  | _, _, .declareWorkers =>
    expectedTokens "declare Spec : constant String := Units.Prefix (Sources, Units.Package_Specification);" ++
    expectedTokens "First : constant Literal_Position := Skip_At (Spec, Package_Word (Spec, 1, \"package\"));" ++
    expectedTokens "Last : constant Literal_Position := Name_After (Spec, First); begin" ++
    reject (expectedTokens "not Package_Name_Allowed (Spec, (First, Last))") ++
    expectedTokens "Info.Name_First := First; Info.Name_After := Last; Frame := (Initial_State with delta" ++
    expectedTokens "Position => Spark_Pragma_After (Spec, Take_Token (Spec, Last, Is_Keyword))," ++
    expectedTokens "Package_First => First, Package_After => Last);" ++
    frameGuard "spec" ++ expectedTokens "Protected_Spec_At (Spec, Frame, Info);" ++ requireFrame ++
    expectedTokens "Declared := Silver_Static_Tasks.Declarations (Spec, Frame.Position, Info);" ++
    requireRows "declared" ++ ["end", ";"]
  | _, _, .completeWorkers =>
    expectedTokens "declare Impl : constant String := Units.Prefix (Sources, Units.Package_Body);" ++
    expectedTokens "Start : constant Cursor := Sources.Units (Units.Package_Body).First;" ++
    expectedTokens "Clauses : constant Names.Context_Result := Names.Read_Context (Impl, Start);" ++
    expectedTokens "First : constant Literal_Position := Skip_At (Impl," ++
    expectedTokens "Package_Word (Impl, Package_Word (Impl, Clauses.After, \"package\"), \"body\"));" ++
    expectedTokens "Last : constant Literal_Position := Name_After (Impl, First); begin" ++
    reject (expectedTokens "not Valid_State (Impl, Frame) or else Clauses.After /= Start" ++
      expectedTokens "or else not Packages.Same_Name (Impl, (First, Last), (Info.Name_First, Info.Name_After))") ++
    expectedTokens "Info.IO_Loaded := Clauses.IO_With or Clauses.Arguments_With;" ++
    expectedTokens "Info.Body_Name_First := First; Info.Body_Name_After := Last; Frame.Context_First := Start;" ++
    expectedTokens "Frame.Position := Spark_Pragma_After (Impl, Take_Token (Impl, Last, Is_Keyword));" ++
    frameGuard "impl" ++ expectedTokens "Protected_Body_At (Impl, Frame, Info);" ++ requireFrame ++
    expectedTokens "Workers := Silver_Static_Tasks.Completions (Impl, Frame.Position, Info, Declared);"
  | _, _, .finish =>
    requireRows "workers" ++ ["end", ";"] ++
    expectedTokens "for I in 1 .. Info.Protected_Routine_Count loop" ++
    reject (expectedTokens "(for all J in 1 .. Workers.Count => Workers.Items (J).Target /= I)") ++
    expectedTokens "end loop; declare Text : constant String := Sources.Pool (1 .. Sources.Used); begin" ++
    reject metadataGuard ++
    expectedTokens "Info.Main_Name := Task_Main (Text, Sources.Units (Units.Main_Body).First," ++
    expectedTokens "(Info.Name_First, Info.Name_After));" ++
    reject (expectedTokens "Info.Units /= Sources.Units or else not Packages.Has_Main_Declaration (Text, Info)" ++
      ["or", "else"] ++ metadataGuard) ++ ["end", ";"]

def Program.render : {i : Phase} → Program i → List String
  | _, .done => expectedTokens "return (Workers, Info); end Inspect_Tasks;"
  | _, .step cmd rest => cmd.render ++ rest.render

/-- Both functions are selected uniquely from the full compiler unit. The
order and defaults of the result record identify the success pair and the
failure return, including the empty topology. -/
structure Checked (spec body : List String) : Prop where
  record : Silver.Lexical.SourceBridge.recordDeclaration "task_inventory" spec = some resultType
  empty : Silver.Source.declaration "no_tasks" spec = some (expectedTokens "constant Task_Inventory := (others => <>)")
  publicHeader : functionHeader "inspect_tasks" ";" spec = some contract
  entryHeader : functionHeader "task_main" "is" body = some mainHeader
  entryBody : ordinaryFunction "task_main" body = some mainBody.render
  inspectHeader : functionHeader "inspect_tasks" "is" body = some signature
  inspectBody : ordinaryFunction "inspect_tasks" body = some program.render

theorem actual : Checked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens where
  record := by decide +kernel
  empty := by decide +kernel
  publicHeader := by decide +kernel
  entryHeader := by decide +kernel
  entryBody := by decide +kernel
  inspectHeader := by decide +kernel
  inspectBody := by decide +kernel

/-- The header in Inspect_Tasks has no ordinary-export loop. Exactly its
guarded declarations and frame update precede the direct protected call. -/
def specEntry (text : Source) (info : Metadata) : SpecificationStart :=
  let first := skipAt text (packageWord text 1 "package")
  let last := nameAfter text first
  if !packageNameAllowed text ⟨first, last⟩ then .returned (rejectedSpecification info) else
  let info := {info with nameFirst := first, nameAfter := last}
  let p := sparkPragmaAfter text (tokenAfter text last (.word "is"))
  let frame := {initialState with position := p, packageFirst := first, packageAfter := last}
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

theorem main_source {text start unitName name} (selected : taskMain text start unitName = name)
    (live : name ≠ {}) : NullMain text start unitName name := by
  simp only [taskMain, Main.eval, mainBody, Lexeme.token, takeAll, List.foldl_cons,
    List.foldl_nil] at selected
  split at selected
  · exact (live selected.symm).elim
  · rename_i agreed
    simp only [Bool.not_eq_true', Bool.not_eq_false] at agreed
    split at selected
    · rename_i done
      exact ⟨agreed, selected.symm, null_consumed done, done⟩
    · exact (live selected.symm).elim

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
