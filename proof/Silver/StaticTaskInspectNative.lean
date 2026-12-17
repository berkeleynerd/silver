module

public import Silver.StaticTaskInventory
public import Silver.SourceDeclarations
public import Silver.ProtectedSpecificationPost

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
open Compose PackageBindings ApplicationUnits ApplicationPackageNames ApplicationPackageDeclarations
open ApplicationAdmission ApplicationPackageBodies ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Initializers MainPhysical.Application
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Silver.SourceBridge (expectedTokens)

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem main_eval (text : Source) (start : Nat) (unitName : NameSpan) :
    mainBody.eval text start unitName = taskMain text start unitName := by
  rfl

/-- The two assignments to P nest Take_Token from the inside out. -/
def renderTake (prior : List String) (items : List Lexeme) : List String :=
  items.foldl (fun tokens item =>
    ["take_token", "(", "text", ","] ++ tokens ++ [",", item.render, ")"]) prior

def mainHeader : List String :=
  expectedTokens "(Text : String; Start : Literal_Position; Unit_Name : Packages.Name_Span) return Packages.Name_Span" ++
  expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
  expectedTokens "and then Start <= Text'Last + 1"

def Main.render (t : Main) : List String :=
  expectedTokens "First : constant Literal_Position := Skip_At (Text," ++
  renderTake ["start"] [t.context] ++
  expectedTokens "); Last : constant Literal_Position := Name_After (Text, First);" ++
  expectedTokens "Name : Packages.Name_Span; P : Literal_Position; begin" ++
  expectedTokens "if not Packages.Same_Name (Text, (First, Last), Unit_Name) then return Packages.No_Name; end if;" ++
  ["p", ":="] ++ renderTake ["last"] [t.separator] ++
  expectedTokens "; Name.First := Skip_At (Text," ++ renderTake ["p"] [t.procedure] ++
  expectedTokens "); Name.After :=" ++ renderTake ["name", ".", "first"] [t.name] ++
  expectedTokens "; P := Spark_Pragma_After (Text," ++ renderTake ["name", ".", "after"] [t.intro] ++
  [")", ";", "p", ":="] ++ renderTake ["p"] t.statements ++
  [";", "p", ":="] ++ renderTake ["p"] t.footer ++
  expectedTokens "; return (if Skip_At (Text, P) = Text'Last + 1 then Name else Packages.No_Name); end Task_Main;"

/-- The active prefix of Workers is the entire domain of the inner
universal. In particular an empty prefix fails every requested index. -/
def checkedTargets (workers : List Reader.Worker) (count : Nat) : Bool :=
  (List.range count).all fun i => !(workers.all fun w => w.target != i + 1)

private theorem worker_test (workers : List Reader.Worker) (id : Nat) :
    (!(workers.all fun w => w.target != id)) = (workers.any fun w => w.target == id) := by
  induction workers with
  | nil => rfl
  | cons worker rest ih =>
    rw [List.all_cons, List.any_cons, Bool.not_and, ih]
    simp only [bne, Bool.not_not]

theorem targets_eq (workers : List Reader.Worker) (count : Nat) :
    checkedTargets workers count = targeted workers count := by
  unfold checkedTargets targeted
  exact congrArg (List.all (List.range count)) (funext fun i => worker_test workers (i + 1))

variable {ctx : CurrentTools.Context} {sources : Bundle}

/-- The states retain the actual returned declaration and body frames.
A failed call exits before we use that frame in the next phase. -/
structure Declared (ctx : CurrentTools.Context) (sources : Bundle) where
  valid : sources.Valid
  first : SpecificationState
  spec : ApplicationPackageDeclarations.SpecificationResult
  entered : specificationStart (modelSpecificationCalls ctx.booleans.condition)
    (sources.prefix .packageSpecification) {units := sources.units} = .loop first
  specified : Specification.read ctx.booleans.condition (sources.prefix .packageSpecification)
    first.exports first.info = spec
  present : spec.exports.position ≠ 0
  named : Reader.declarations (sources.prefix .packageSpecification) spec.exports.position spec.info ≠ []

def Declared.names (d : Declared ctx sources) :=
  Reader.declarations (sources.prefix .packageSpecification) d.spec.exports.position d.spec.info

theorem Declared.units (d : Declared ctx sources) : d.spec.info.units = sources.units := by
  have kept : ∀ first, specificationStart (modelSpecificationCalls ctx.booleans.condition)
      (sources.prefix .packageSpecification) {units := sources.units} = .loop first →
      first.info.units = sources.units := by
    intro first entered
    dsimp only [specificationStart] at entered
    split at entered
    · contradiction
    · split at entered
      · contradiction
      · cases entered
        rfl
  have same := kept d.first d.entered
  rw [← d.specified]
  exact (Specification.read_post ctx.booleans.condition _ d.first.exports d.first.info).1.trans same

/-- The incoming cursor satisfies Task_Context's precondition. The same
Header value supplies both Package_Word and the periodic discriminator. -/
theorem header (valid : sources.Valid) :
    let start := (sources.units .packageBody).first
    let text := sources.prefix .packageBody
    let h := Reader.taskContext text start
    BodyContext.context text start = {after := h} ∧ Reader.selected sources = (h != start) := by
  have span := sources.span_bounds valid .packageBody
  have inside : 1 ≤ (sources.units .packageBody).first ∧
      (sources.units .packageBody).first ≤ (sources.prefix .packageBody).length + 1 := by
    rw [sources.prefix_length valid]
    omega
  simp only [BodyContext.context, inside, ↓reduceIte, Reader.selected, and_self]

/-- Task_Context never installs an input/output context. This is the
constant False assigned by Inspect_Tasks at the shared startUnit update. -/
theorem no_context_io (text : Source) (start : Nat) :
    let clauses := BodyContext.context text start
    (clauses.ioWith || clauses.argumentsWith) = false := rfl

/-- Start is the original source offset. The shared body-entry helper
uses Info.Units, whose preservation follows from the preceding commands. -/
def bodyEntry (text : Source) (start : Nat) (frame : ParserState) (info : Metadata) : UnitStep :=
  let clauses := BodyContext.context text start
  let first := skipAt text (packageWord text (packageWord text clauses.after "package") "body")
  let last := nameAfter text first
  if !sameName (metadataText text) ⟨first, last⟩ ⟨info.nameFirst, info.nameAfter⟩ then .returned ⟨info, false⟩
  else
    let info := {info with
      ioLoaded := clauses.ioWith || clauses.argumentsWith
      bodyNameFirst := first
      bodyNameAfter := last}
    let frame := {frame with
      contextFirst := start
      position := sparkPragmaAfter text (tokenAfter text last (.word "is"))}
    if frame.position = 0 then .returned ⟨info, false⟩ else .continued ⟨frame, info, .objects⟩

def Declared.calls (d : Declared ctx sources) :=
  BodyContext.calls (PackageReaders.unitCalls (.packed sources .packageBody) (bodyLength d.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)

private theorem entry_at (reader : BooleanElaboration.Native.Reader)
    (completion : Source → ParserState → Metadata → CompletionResult)
    (text : Source) (exports : ParserState) (info : Metadata) :
    bodyEntry text (info.units .packageBody).first exports info =
      startUnit (BodyContext.calls (unitReaders reader completion)) text exports info := by
  dsimp only [bodyEntry, startUnit, BodyContext.calls, unitReaders]

theorem Declared.entry_eq (d : Declared ctx sources) :
    bodyEntry (sources.prefix .packageBody) (sources.units .packageBody).first d.spec.exports d.spec.info =
      startUnit d.calls (sources.prefix .packageBody) d.spec.exports d.spec.info := by
  rw [← d.units]
  exact entry_at ctx.booleans.condition
    (PackageReaders.completion (.packed sources .packageBody) (bodyLength d.valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary) _ _ _

structure Completed (ctx : CurrentTools.Context) (sources : Bundle) where
  d : Declared ctx sources
  outer : UnitState
  result : CompletionResult
  bodyState : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) d.spec.exports = true
  started : startUnit d.calls (sources.prefix .packageBody) d.spec.exports d.spec.info = .continued outer
  read : BodyFrame.readBody (Completion.step (MainPhysical.expression (.packed sources .packageBody))
    (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength d.valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary))
    (sources.prefix .packageBody) outer.globals outer.info = result
  closed : result.globals.position ≠ 0

def Completed.workers (p : Completed ctx sources) :=
  Reader.completions (sources.prefix .packageBody) p.result.globals.position p.result.info p.d.names
    (Reader.selected sources)

def Completed.complete (p : Completed ctx sources) :=
  completeMetadata (metadataText (sources.pool.take sources.used)) p.result.info

def Completed.original (p : Completed ctx sources) (before : p.complete = true) :
    OriginalPrefix ctx sources :=
  ⟨p.d.valid, p.d.first, p.d.spec, p.outer, p.result, p.d.entered, p.d.specified,
    p.d.present, (Reader.declarations_shape p.d.named).1, p.bodyState, p.started, p.read,
    p.closed, before⟩

/-- The final guards observe the copy with Main_Name installed. -/
def install (sources : Bundle) (info : Metadata) : Metadata :=
  {info with
    mainName := mainBody.eval (sources.pool.take sources.used) (sources.units .mainBody).first
      ⟨info.nameFirst, info.nameAfter⟩}

theorem installed (p : Completed ctx sources) (h : p.complete = true) :
    install sources p.result.info = (p.original h).finalInfo := by
  unfold install
  rw [main_eval] <;> rfl

/-- Command types make it impossible to use a worker list before reading
the declaration list or to return an inventory without checking both
versions of the metadata. -/
inductive Phase | input | validated | specification | completion | inventory

def Store (ctx : CurrentTools.Context) (sources : Bundle) : Phase → Type
  | .input => Unit
  | .validated => PLift sources.Valid
  | .specification => Declared ctx sources
  | .completion => Completed ctx sources
  | .inventory => Inventory ctx sources

inductive Command : Phase → Phase → Type
  | charge : Command .input .validated
  | declareWorkers : Command .validated .specification
  | completeWorkers : Command .specification .completion
  | finish : Command .completion .inventory

abbrev Answer (ctx : CurrentTools.Context) (sources : Bundle) := Option (Inventory ctx sources)

def charge (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable)
    (k : PLift sources.Valid → Answer ctx sources) : Answer ctx sources := do
  if layout : sources.Layout then
    let input := sources.pool.take sources.used
    unless ctx.imports.allowedSource input do return ← none
    let _ ← chargeUnits (ctx.callbacks sources bounded) sources originalKinds maxConcatenations
    k ⟨⟨bounded, layout⟩⟩
  else none

def declareWorkers (ok : PLift sources.Valid) (k : Declared ctx sources → Answer ctx sources) :
    Answer ctx sources :=
  let text := sources.prefix .packageSpecification
  let reader := ctx.booleans.condition
  match entered : specificationStart (modelSpecificationCalls reader) text {units := sources.units} with
  | .returned _ => none
  | .loop first =>
    if !ApplicationPackageFrames.stateValid text first.exports then none else
    let spec := Specification.read reader text first.exports first.info
    if present : spec.exports.position = 0 then none else
    let names := Reader.declarations text spec.exports.position spec.info
    if named : names = [] then none else k ⟨ok.down, first, spec, entered, rfl, present, named⟩

def completeWorkers (d : Declared ctx sources) (k : Completed ctx sources → Answer ctx sources) :
    Answer ctx sources :=
  let impl := sources.prefix .packageBody
  let reader := ctx.booleans.condition
  if valid : ApplicationPackageFrames.stateValid impl d.spec.exports then
    match started : startUnit d.calls impl d.spec.exports d.spec.info with
    | .returned _ => none
    | .continued outer =>
      if !ApplicationPackageFrames.stateValid impl outer.globals then none else
      let result := BodyFrame.readBody
        (Completion.step (MainPhysical.expression (.packed sources .packageBody))
          (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength d.valid.1)
            reader ctx.imports.cells ctx.imports.ordinary))
        impl outer.globals outer.info
      if closed : result.globals.position = 0 then none else
      k ⟨d, outer, result, valid, started, rfl, closed⟩
  else none

def finish (p : Completed ctx sources) (k : Inventory ctx sources → Answer ctx sources) :
    Answer ctx sources :=
  if present : p.workers = [] then none else
  if covered : checkedTargets p.workers p.result.info.protectedRoutineCount then
    if complete : p.complete then
      let r := p.original complete
      let info := install sources p.result.info
      let text := metadataText (sources.pool.take sources.used)
      if layout : unitsEqual info.units sources.units then
        if main : hasMainDeclaration text info then
          if final : completeMetadata text info then
            if entries : validTaskEntries (sources.pool.take sources.used) info then
              have same : info = r.finalInfo := installed p complete
              k ⟨r, p.d.named, present,
                (targets_eq p.workers p.result.info.protectedRoutineCount).symm.trans covered,
                (unitsEqual_iff r.finalInfo.units sources.units).mp (by rw [← same]; exact layout),
                by rw [← same]; exact main,
                by rw [← same]; exact final,
                by rw [← same]; exact entries⟩
            else none
          else none
        else none
      else none
    else none
  else none

def Command.exec (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable) :
    {i j : Phase} → Command i j → Store ctx sources i →
      (Store ctx sources j → Answer ctx sources) → Answer ctx sources
  | _, _, .charge, _ => InspectNative.charge ctx sources bounded
  | _, _, .declareWorkers, ok => InspectNative.declareWorkers ok
  | _, _, .completeWorkers, d => InspectNative.completeWorkers d
  | _, _, .finish, p => InspectNative.finish p

inductive Program : Phase → Type
  | done : Program .inventory
  | step {i j} (cmd : Command i j) (rest : Program j) : Program i

def program : Program .input :=
  .step .charge (.step .declareWorkers (.step .completeWorkers (.step .finish .done)))

def Program.exec (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable) :
    {i : Phase} → Program i → Store ctx sources i → Answer ctx sources
  | _, .done, inventory => some inventory
  | _, .step op rest, input => op.exec ctx sources bounded input
      (fun next => Program.exec ctx sources bounded rest next)

def run (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable) :
    Answer ctx sources :=
  program.exec ctx sources bounded ()

def modelEnd (p : Completed ctx sources) : Answer ctx sources :=
  if complete : p.complete then finalize (p.original complete) p.d.named else none

/-- Moving the pre-Main metadata check ahead of the pure suffix lookup,
as in the inventory equation, cannot turn a failure into a success. -/
theorem finish_eq (p : Completed ctx sources) : finish p some = modelEnd p := by
  unfold finish modelEnd
  by_cases good : p.complete = true
  · simp only [dite_eq_left good, finalize, targets_eq, installed p good] <;> rfl
  · simp only [dite_eq_right good]
    split
    · rfl
    · split <;> rfl

/-- The typed prefix is shared by the source command and inventory forms.
This continuation is reached only after both nonzero protected readers. -/
def throughBody (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable)
    (k : Completed ctx sources → Answer ctx sources) : Answer ctx sources :=
  charge ctx sources bounded (fun ok => declareWorkers ok (fun d => completeWorkers d k))

/-- No layout, acceptance, successful reader or successful tool premise.
The return option represents No_Tasks or the checked pair Workers, Info. -/
theorem run_eq (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable) :
    run ctx sources bounded = inspect ctx sources bounded := by
  change throughBody ctx sources bounded (fun p => finish p some) = _
  rw [show (fun p : Completed ctx sources => finish p some) = modelEnd from funext finish_eq] <;> rfl

end Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
