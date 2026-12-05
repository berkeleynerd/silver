module

public import Silver.ScalarWorkerLoopStatements
public import Silver.ScalarControlApplicationSource
public import Silver.PredicateLoopNative

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop.Program
open Compose Predicate ConditionNative.Reached PackageBindings ApplicationPackages Initializers.MainPhysical
open Initializers.MainPhysical.WorkerScanner ScalarExpression.Native

/-- Both loop implementations evaluate the operands at the incoming flow,
before widening. Their source unions every read-effect field in this order. -/
inductive ReadMask
  | incoming | low | high | union (left right : ReadMask)

def ReadMask.eval (before : ApplicationScan) (bounds : Counted.Bounds) : ReadMask → ScalarReadEffects.ReadEffect
  | .incoming => before.readEffect
  | .low => bounds.low.reads
  | .high => bounds.high.reads
  | .union a b => ScalarReadEffects.unionReads (a.eval before bounds) (b.eval before bounds)

def ReadMask.render (result : List String) : ReadMask → List String
  | .incoming => result ++ [".", "reads"]
  | .low => ["low", ".", "reads"]
  | .high => ["high", ".", "reads"]
  | .union a b => ["scalar_expressions", ".", "union_reads", "("] ++ a.render result ++ [","] ++ b.render result ++ [")"]

inductive MaskField | reads | writes | directUses | calledUses | outputOnInvalid

def MaskField.name : MaskField → String
  | .reads => "reads" | .writes => "writes" | .directUses => "direct_uses"
  | .calledUses => "called_uses" | .outputOnInvalid => "output_on_invalid"

def MaskField.copy (source target : ApplicationScan) : MaskField → ApplicationScan
  | .reads => target.withReadEffect source.readEffect
  | .writes => {target with writes := source.writes}
  | .directUses => {target with scan := {target.scan with directUses := source.scan.directUses}}
  | .calledUses => {target with scan := {target.scan with calledUses := source.scan.calledUses}}
  | .outputOnInvalid => {target with scan := {target.scan with outputOnInvalid := source.scan.outputOnInvalid}}

def copyMasks (fields : List MaskField) (source target : ApplicationScan) : ApplicationScan :=
  fields.foldl (fun result field => field.copy source result) target

def renderCopies (fields : List MaskField) (source target : List String) : List String :=
  fields.flatMap fun f => target ++ [".", f.name, ":="] ++ source ++ [".", f.name, ";"]

/-- The constructor order gives the binder rejection, OF arm, Range query,
and counted fallback. Entering a different arm changes which imports run. -/
inductive Header
  | binder (rest : Header)
  | iterable (otherwise : Header)
  | range (otherwise : Header)
  | counted (mask : ReadMask)

def header : Header := .binder (.iterable (.range (.counted (.union .incoming (.union .low .high)))))

def Header.eval {file} (form : Scanner) (s : Site file) (bound : Nat → FullResult)
    (finish : Result → Option Result) : Header → Option Result
  | .binder rest => if !s.allowed form then none else rest.eval form s bound finish
  | .iterable other =>
    if loopIsArray file.prefixBytes s.before.scan then
      if loopArrayAllowed file.prefixBytes s.ctx s.before.scan then finish s.arrayResult else none
    else other.eval form s bound finish
  | .range other =>
    if (loopRange file.prefixBytes s.ctx s.before.scan).after ≠ 0 then finish s.rangeResult
    else other.eval form s bound finish
  | .counted mask =>
    let low := bound (loopLowerPosition file.prefixBytes s.before.scan)
    let high := bound (Counted.upperStart file.prefixBytes low.after)
    let pair : Counted.Bounds := ⟨low, high⟩
    let input := (s.positioned (fixedAfter file.prefixBytes high.after "loop" true)).withReadEffect (mask.eval s.before pair)
    finish ⟨input, Integer.loopBounds low.bounds high.bounds, Integer.loopDefinite low.bounds high.bounds⟩

structure Body where
  opening : Header
  enterMasks : List MaskField
  childStop : BodyStop
  exitMasks : List MaskField
  footer : List ShellToken

def body : Body :=
  ⟨header, [.reads, .writes, .directUses, .calledUses, .outputOnInvalid], .endOnly, [.reads, .writes, .directUses, .calledUses, .outputOnInvalid], [.word "end", .word "loop", .symbol ";"]⟩

def boundWorker {file} (w : PhysicalWorkers) (ctx : Predicate.Native.Context) (s : Site file) : Nat → FullResult :=
  w.integerAt (bodyInputs file.prefixBytes ctx s.catalog ⟨s.binder, Counted.mode, none⟩) s.before.scan.facts

def Body.child {file form} (tree : Body) (s : Site file) (r : Result) (calls : ChildCalls form) : ApplicationScan :=
  let frame := s.enter r
  let inside := copyMasks tree.enterMasks r.input {frame with
    reads := emptyStateSet
    writes := emptyStateSet
    watchedObject := false
    queriesValidity := false
    scan := {frame.scan with directUses := {}, calledUses := {}, outputOnInvalid := false}}
  match calls with
  | .ordinary read => read (s.inner r) inside tree.childStop
  | .application read _ => read (s.inner r) inside tree.childStop true

def Body.close {file} (tree : Body) (s : Site file) (r : Result) (inside : ApplicationScan) : ApplicationScan :=
  let frame := s.afterBody r inside
  let output := copyMasks tree.exitMasks inside {frame with
    reads := r.input.reads
    writes := r.input.writes
    watchedObject := r.input.watchedObject
    queriesValidity := r.input.queriesValidity
    scan := {frame.scan with
      directUses := r.input.scan.directUses
      calledUses := r.input.scan.calledUses
      outputOnInvalid := r.input.scan.outputOnInvalid}}
  tree.footer.foldl (Ordinary.token file.prefixBytes) output

def Body.execute {file} (tree : Body) (form : Scanner) (s : Site file) (bound : Nat → FullResult)
    (calls : ChildCalls form) : ApplicationScan :=
  match tree.opening.eval form s bound (finish s.before) with
  | none => Basic.invalid s.before
  | some r =>
    let inside := tree.child s r calls
    if !childAllowed s.before inside form then Basic.invalid s.before else
    let result := tree.close s r inside
    if result.scan.position ≤ s.before.scan.position ∨ !outerAllowed calls s.ctx result then Basic.invalid s.before else result

theorem worker_header {file} (w : PhysicalWorkers) (ctx : Predicate.Native.Context) (form : Scanner) (s : Site file) :
    header.eval form s (boundWorker w ctx s) (finish s.before) = loopHeader w ctx form s := rfl

attribute [local irreducible] Counted.read Site.allowed loopIsArray loopArrayAllowed loopRange finish fixedAfter

theorem original_header {file} (form : Scanner) (s : Site file) :
    header.eval form s (Counted.read file s.ctx s.catalog s.binder none s.before.scan.facts s.bodies s.lengths)
      (finish s.before) = read form s := by
  simp only [header, Header.eval, read, Site.countedResult, Site.pair, Counted.readBounds,
    Counted.Bounds.input, Counted.Bounds.opening, Site.positioned, ReadMask.eval]

theorem child_result {file form} (s : Site file) (r : Result) (calls : ChildCalls form) :
    body.child s r calls = calls.run s r := by cases calls <;> rfl

theorem close_result {file} (s : Site file) (r : Result) (inside : ApplicationScan) :
    body.close s r inside = ending s r inside := rfl

theorem worker {file} (w : PhysicalWorkers) (ctx : Predicate.Native.Context) (form : Scanner)
    (s : Site file) (calls : ChildCalls form) :
    body.execute form s (boundWorker w ctx s) calls = loopStatement w ctx form s calls := by
  unfold Body.execute loopStatement
  rw [show body.opening = header from rfl, worker_header]
  cases loopHeader w ctx form s with
  | none => rfl
  | some r => simp only [child_result, close_result]

theorem execution {file} (form : Scanner) (s : Site file) (calls : ChildCalls form) :
    body.execute form s (Counted.read file s.ctx s.catalog s.binder none s.before.scan.facts s.bodies s.lengths) calls =
      statement form s calls := by
  unfold Body.execute statement
  rw [show body.opening = header from rfl, original_header]
  cases read form s with
  | none => rfl
  | some r => simp only [child_result, close_result]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop.Program
