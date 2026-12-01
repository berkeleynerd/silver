module

public import Silver.ScalarControlOrdinaryDomain

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate BodyNative Compose ApplicationPackages ControlBlocks

inductive Routine
  | statement | loopBody | conditional | alternative
  | tailModel (stop : BodyStop) | tail (stop : BodyStop) | read (stop : BodyStop)

abbrev BodyReader := Routine → Scope → ApplicationScan → ApplicationScan

noncomputable def OriginalBody.recursive {file} (p : OriginalBody file) (run : BodyReader) : Calls where
  condition := p.condition
  basic := fun scope before => (p.site scope before).read
  statement := run .statement
  loopBody := run .loopBody
  conditional := run .conditional
  alternative := run .alternative
  tailModel := fun scope before stop => run (.tailModel stop) scope before
  tail := fun scope before stop => run (.tail stop) scope before
  read := fun scope before stop => run (.read stop) scope before

def loopChildren (run : BodyReader) (scope : Scope) : Loop.ChildCalls .ordinary :=
  .ordinary (fun ctx before stop => run (.read stop) {scope with ctx} before)

noncomputable def OriginalBody.transition {file} (p : OriginalBody file) (run : BodyReader) : BodyReader :=
  fun routine scope before =>
    let recurs := p.recursive run
    match routine with
    | .statement => model recurs {scope, before} dispatch
    | .loopBody => Loop.statement .ordinary (p.loopSite scope before) (loopChildren run scope)
    | .conditional => execute recurs {scope, before} conditionalFunction
    | .alternative => execute recurs {scope, before} alternativeFunction
    | .tailModel stop => model recurs {scope, before, stop} tailModelBody
    | .tail stop => run (.tailModel stop) scope before
    | .read stop => execute recurs {scope, before, stop} readFunction

/-- Each recursive invocation consumes a level. Each same-level basic or
condition call uses the physical reader at its actual source context. -/
noncomputable def OriginalBody.executeFuel {file} (p : OriginalBody file) : Nat → BodyReader
  | 0 => fun _ _ before => Basic.invalid before
  | n + 1 => p.transition (p.executeFuel n)

def Strict : Routine → Bool
  | .statement | .loopBody | .conditional | .read _ => true
  | .alternative | .tailModel _ | .tail _ => false

structure Successor {file} (p : OriginalBody file) (scope : Scope) (before after : ApplicationScan) : Prop where
  bounded : after.scan.position ≤ file.prefixBytes.length + 1
  facts : ReaderDomain scope.ctx after.scan.facts
  flag : after.allowProcedureCalls = before.allowProcedureCalls
  forward : before.scan.position ≤ after.scan.position

theorem Successor.entry {file p scope before after} (step : Successor (file := file) p scope before after)
    (localFrame : p.Local scope) (entry : p.Entry scope before) : p.Entry scope after :=
  entry.withScan localFrame.role after (Nat.le_trans entry.started step.forward) step.bounded step.facts.cells step.facts.path

abbrev OriginalBody.Reading {file} (p : OriginalBody file) (scope : Scope) (flag : Bool) (before after : ApplicationScan) :=
  BlockReading file scope (p.sources.bodies scope.catalog) p.layout (p.sources.lengths [] scope.ctx) (p.Traits scope flag) before after

structure Result {file} (p : OriginalBody file) (routine : Routine) (scope : Scope) (before after : ApplicationScan) : Prop where
  returned : Successor p scope before after
  advanced : Strict routine = true → before.scan.position < after.scan.position
  original : match routine with
    | .alternative => ∃ start, start.scan.facts = before.scan.facts ∧ p.Reading scope before.allowProcedureCalls start after
    | _ => p.Reading scope before.allowProcedureCalls before after

def Routine.Selected (routine : Routine) (scope : Scope) (before : ApplicationScan) : Prop :=
  match routine with
  | .conditional => fixedAfter scope.text before.scan.position "if" true ≠ 0
  | .loopBody => fixedAfter scope.text before.scan.position "for" true ≠ 0
  | _ => True

def OriginalBody.SoundCalls {file} (p : OriginalBody file) (run : BodyReader) : Prop :=
  ∀ routine scope before, p.Local scope → p.Entry scope before → routine.Selected scope before → (run routine scope before).scan.position ≠ 0 →
    Result p routine scope before (run routine scope before)

theorem OriginalBody.Entry.basicResult {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (localFrame : p.Local scope) (positive : (p.site scope before).read.scan.position ≠ 0) :
    Result p .statement scope before (p.site scope before).read := by
  obtain ⟨decoded, flag, advance⟩ := entry.basic positive
  have next := entry.basicReturned localFrame.role positive
  exact ⟨⟨next.bounded, ⟨next.compatible, next.path⟩, flag, Nat.le_of_lt advance⟩, fun _ => advance, ⟨decoded⟩⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
