module

public import Silver.ScalarControlOrdinaryEquations
public import Silver.ScalarControlSourceTrace
public import Silver.ScalarControlLoopReading
public import Silver.ScalarControlSourceLeaf

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Compose Predicate Packages PackageBindings ApplicationPackages ControlBlocks
open SourceTree (Node)

noncomputable def guardNode {file} (p : OriginalBody file) (calls : Calls) (scope : Scope)
    (before : ApplicationScan) (word : String) : Option (Node Invocation) := do
  let a := arm calls scope before word
  let g ← Control.reached file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog)
    (p.sources.lengths [] scope.ctx) a.tested
  return .conditional g ⟨.read .arm, scope, a.positive⟩ ⟨.alternative, scope, a.negative⟩

/-- Every child key is the invocation reached by the original ranked call.
Both masks are carried by the actual scans at guard, alternative and loop
entries. Read_Body has a mandatory first statement before its tail's stop
test, whereas Body_Tail_Model tests the actual stop at its incoming cursor. -/
noncomputable def stepWith {file} (p : OriginalBody file) (run : BodyReader) (routine : Routine)
    (scope : Scope) (before : ApplicationScan) : Option (Node Invocation) :=
  let calls := p.recursive run
  let next := run .statement scope before
  let stmt : Invocation := ⟨.statement, scope, before⟩
  match routine with
  | .statement =>
    if before.scan.position = 0 then none
    else if fixedAfter scope.text before.scan.position "if" true ≠ 0 then some (.follow ⟨.conditional, scope, before⟩)
    else if fixedAfter scope.text before.scan.position "for" true ≠ 0 then some (.follow ⟨.loopBody, scope, before⟩)
    else (p.site scope before).block.map Node.leaf
  | .conditional =>
    if (conditional calls scope before).scan.position = 0 then none else guardNode p calls scope before "if"
  | .alternative =>
    if before.scan.position = 0 then none else
    if fixedAfter scope.text before.scan.position "elsif" true ≠ 0 then guardNode p calls scope before "elsif"
    else if fixedAfter scope.text before.scan.position "else" true ≠ 0 then
      some (.follow ⟨.read .endOnly, scope, token scope.text before (.word "else")⟩)
    else if fixedAfter scope.text before.scan.position "end" true ≠ 0 then some (.leaf .empty) else none
  | .loopBody => do
    let s := p.loopSite scope before
    let r ← Loop.read .ordinary s
    let header ← s.header
    let inner := p.innerScope scope before r
    let inside := (loopChildren run scope).run s r
    if inside.scan.position ≤ before.scan.position ∨ (Loop.ending s r inside).scan.position ≤ before.scan.position then none
    else some (.iteration (s.inner r) (s.ctx.scalarNames.length + 1) header ⟨.read .endOnly, inner, s.enter r⟩)
  | .read stop =>
    if next.scan.position = 0 then none else some (.sequence stmt ⟨.tail stop, scope, next⟩)
  | .tail stop => some (.follow ⟨.tailModel stop, scope, before⟩)
  | .tailModel stop =>
    if before.scan.position = 0 then none else
    if atBodyStop scope.text before.scan.position stop then some (.leaf .empty) else
    if next.scan.position ≤ before.scan.position then none else some (.sequence stmt ⟨.tailModel stop, scope, next⟩)

noncomputable def sourceStep {file} (p : OriginalBody file) (site : Invocation) : Option (Node Invocation) :=
  stepWith p (below file site p.nativeRead) site.routine site.scope site.before

abbrev SourceTrace {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) (stop : BodyStop)
    (required : Bool) (code : Block) : Prop :=
  SourceTree.Trace (sourceStep p) ⟨.bodyCall stop required, scope, before⟩ code

theorem SourceTrace.unique {file p scope before stop required a b}
    (x : SourceTrace (file := file) p scope before stop required a) (y : SourceTrace p scope before stop required b) :
    a = b := SourceTree.Trace.unique x y

structure SourceBlock {file} (p : OriginalBody file) (scope : Scope) (flag : Bool) (before after : ApplicationScan)
    (code : Block) : Prop where
  source : Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout (p.sources.lengths [] scope.ctx)
    before code after
  traits : p.Traits scope flag code

theorem SourceBlock.empty {file} (p : OriginalBody file) (scope : Scope) (flag : Bool) (before : ApplicationScan) :
    SourceBlock p scope flag before before .empty := ⟨.empty, p.empty_traits ..⟩

theorem SourceBlock.append {file p scope flag before middle after x y}
    (one : SourceBlock (file := file) p scope flag before middle x) (two : SourceBlock p scope flag middle after y) :
    SourceBlock p scope flag before after (x.append y) := ⟨one.source.append two.source, p.append_traits one.traits two.traits⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
