module

public import Silver.ScalarWorkerOrdinaryScanner
public import Silver.ScalarControlOrdinarySource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.OrdinaryTailSource
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached ControlNative
open ApplicationPackages SourceBridge
open Predicate.BodyNative (ScanExpr)
open ControlNative.Ordinary (OriginalBody PhysicalEntry PhysicalLengths)

inductive Position
  | field (scan : ScanExpr)
  | saved
  | zero

def Position.render : Position → List String
  | .field scan => scan.render ++ [".", "position"]
  | .saved => ["before"]
  | .zero => ["0"]

def Position.eval (c : Ordinary.Calls) (f : Ordinary.Frame) (saved : Nat) : Position → Nat
  | .field scan => (Ordinary.value c f scan).scan.position
  | .saved => saved
  | .zero => 0

inductive Guard
  | eq (left right : Position)
  | ne (left right : Position)
  | le (left right : Position)
  | atStop (position : Position)
  | neg (test : Guard)
  | andThen (first second : Guard)

def Guard.render : Guard → List String
  | .eq a b => a.render ++ ["="] ++ b.render
  | .ne a b => a.render ++ ["/="] ++ b.render
  | .le a b => a.render ++ ["<="] ++ b.render
  | .atStop p => ["at_body_stop", "(", "text", ","] ++ p.render ++ [",", "stop", ")"]
  | .neg test => ["not"] ++ test.render
  | .andThen a b => a.render ++ ["and", "then"] ++ b.render

def Guard.eval (c : Ordinary.Calls) (f : Ordinary.Frame) (saved : Nat) : Guard → Bool
  | .eq a b => decide (a.eval c f saved = b.eval c f saved)
  | .ne a b => decide (a.eval c f saved ≠ b.eval c f saved)
  | .le a b => decide (a.eval c f saved ≤ b.eval c f saved)
  | .atStop p => atBodyStop f.scope.text (p.eval c f saved) f.stop
  | .neg test => !test.eval c f saved
  | .andThen a b => a.eval c f saved && b.eval c f saved

/-- Runtime operations in the native while-loop and both return branches.
The two nested declare blocks contain only Static bindings and proof calls. -/
structure Body where
  initial : ScanExpr
  condition : Guard
  save : Position
  next : ScanExpr
  stalled : Guard
  reject : ScanExpr
  empty : Guard
  invalid : ScanExpr
  success : ScanExpr

def implementation : Body :=
  let p := Position.field .result
  ⟨.input, .andThen (.ne p .zero) (.neg (.atStop p)), p, .statement .result,
    .le p .saved, .invalid .result, .eq p .zero, .invalid .result, .result⟩

def staticTail (argument : String) : List String :=
  expectedTokens "Body_Tail_Model (Text, Context," ++ [argument] ++ expectedTokens ", Stop, Catalog, Procedure_Catalog)"

def assertion (formula : List String) : List String :=
  expectedTokens "pragma Assert (Static =>" ++ formula ++ expectedTokens ");"

def iterationProof : List String :=
  expectedTokens "pragma Loop_Invariant (Valid_Body (Text, Context, Result)); pragma Loop_Invariant (Result.Position >= Scan.Position);" ++
  expectedTokens "pragma Loop_Invariant (Static =>" ++ staticTail "scan" ++ ["="] ++ staticTail "result" ++
  expectedTokens "); pragma Loop_Variant (Increases => Result.Position); declare Next : constant Body_Scan (Scan.Count) :=" ++
  (ScanExpr.statement .result).render ++ expectedTokens "with Ghost => Static; Tail : constant Body_Scan (Scan.Count) :=" ++
  staticTail "result" ++ expectedTokens "with Ghost => Static; begin" ++
  assertion (expectedTokens "Tail =" ++ staticTail "result" ++
    expectedTokens "and then Tail = (if Next.Position <= Result.Position then Invalid_Body_Model (Next) else" ++ staticTail "next" ++ [")"])

def stepProof : List String := assertion (staticTail "scan" ++
  expectedTokens "= (if Result.Position <= Before then Invalid_Body_Model (Result) else" ++ staticTail "result" ++ [")"])

def rejectedProof := assertion (expectedTokens "Invalid_Body (Result) =" ++ staticTail "scan")

def exitProof : List String :=
  expectedTokens "declare Original_Tail : constant Body_Scan (Scan.Count) :=" ++ staticTail "scan" ++
  expectedTokens "with Ghost => Static; Tail : constant Body_Scan (Scan.Count) :=" ++ staticTail "result" ++
  expectedTokens "with Ghost => Static; begin" ++ assertion (expectedTokens "Original_Tail = Tail")

def returnedProof (invalid : Bool) : List String := assertion (expectedTokens "Tail =" ++ staticTail "result" ++
  expectedTokens "and then Tail =" ++ (if invalid then expectedTokens "Invalid_Body_Model (Result)" else ["result"]))

/-- Fixed fragments retain the complete annotation and ghost-declaration tokens.
Executable expressions in this rendering are the fields interpreted by `Body.loop`. -/
def Body.render (b : Body) : List String :=
  expectedTokens "Result : Body_Scan (Scan.Count) :=" ++ b.initial.render ++
  expectedTokens "; Before : Literal_Position; begin while" ++ b.condition.render ++ ["loop"] ++ iterationProof ++
  expectedTokens "Before :=" ++ b.save.render ++ expectedTokens "; Result :=" ++ b.next.render ++ [";"] ++
  stepProof ++ ["if"] ++ b.stalled.render ++ ["then"] ++ rejectedProof ++ ["return"] ++ b.reject.render ++
  expectedTokens "; end if; end; end loop;" ++ exitProof ++ ["if"] ++ b.empty.render ++ ["then"] ++ returnedProof true ++
  rejectedProof ++ ["return"] ++ b.invalid.render ++ expectedTokens "; end if;" ++ returnedProof false ++
  expectedTokens "Lemma_Flow_Equality (Original_Tail.Facts, Tail.Facts); Lemma_Flow_Equality (Tail.Facts, Result.Facts);" ++
  assertion (expectedTokens "Original_Tail = Result") ++ assertion (["result", "="] ++ staticTail "scan") ++
  ["return"] ++ b.success.render ++ expectedTokens "; end; end Body_Tail;"

def scanVariable : ScanExpr → Bool
  | .input | .result => true
  | _ => false

def scanValue : ScanExpr → Bool
  | .invalid scan | .statement scan => scanVariable scan
  | scan => scanVariable scan

def Position.scoped (assigned : Bool) : Position → Bool
  | .field scan => scanVariable scan
  | .saved => assigned
  | .zero => true

def Guard.primary (assigned : Bool) : Guard → Bool
  | .atStop p => p.scoped assigned
  | _ => false

def Guard.relation (assigned : Bool) : Guard → Bool
  | .eq a b | .ne a b | .le a b => a.scoped assigned && b.scoped assigned
  | .neg operand => operand.primary assigned
  | test => test.primary assigned

def Guard.scoped (assigned : Bool) : Guard → Bool
  | .andThen a b => a.relation assigned && b.relation assigned
  | test => test.relation assigned

/-- An unparenthesized `not` has a Boolean primary as its operand and each
side of `and then` is a relation. `Before` is in scope for comparison only
after its assignment. The initial scan is available before `Result` exists. -/
def Body.checked (b : Body) : Bool :=
  (match b.initial with | .input => true | _ => false) &&
  b.condition.scoped false && b.save.scoped false && scanValue b.next && b.stalled.scoped true &&
  scanValue b.reject && b.empty.scoped false && scanValue b.invalid && scanValue b.success

structure Checked (tokens : List String) : Prop where
  tree : implementation.checked = true
  body : BooleanDeclarationNative.SourceChecks.ordinaryFunction "body_tail" tokens = some implementation.render
  ghost : procedureHeader "lemma_flow_equality" "is" tokens = some (expectedTokens
    "(Left, Right : Scalar_Flow) with Ghost => Static, Global => null, Pre => Left = Right, Post => Same_Flow (Left, Right)")

/-- The argument `fuel` bounds iterations in the executable denotation.
A stalled statement returns Invalid_Body of its own full result. -/
def Body.loop (b : Body) (c : Ordinary.Calls) (scope : Ordinary.Scope) (input : ApplicationScan) (stop : BodyStop) :
    Nat → Nat → ApplicationScan → Option ApplicationScan
  | 0, _, _ => none
  | fuel + 1, saved, result =>
    let s : Ordinary.Frame := {scope, before := input, result, stop}
    if b.condition.eval c s saved then
      let prior := b.save.eval c s saved
      let next := Ordinary.value c s b.next
      let moved := {s with result := next}
      if b.stalled.eval c moved prior then some (Ordinary.value c moved b.reject)
      else b.loop c scope input stop fuel prior next
    else if b.empty.eval c s saved then some (Ordinary.value c s b.invalid)
    else some (Ordinary.value c s b.success)

def Body.eval (b : Body) (c : Ordinary.Calls) (scope : Ordinary.Scope) (input : ApplicationScan) (stop : BodyStop)
    (fuel saved : Nat) : Option ApplicationScan :=
  b.loop c scope input stop fuel saved (Ordinary.value c {scope, before := input, stop} b.initial)

private theorem iteration (c : Ordinary.Calls) (scope : Ordinary.Scope) (input : ApplicationScan) (stop : BodyStop)
    (fuel saved : Nat) (result : ApplicationScan) :
    implementation.loop c scope input stop (fuel + 1) saved result =
      if result.scan.position = 0 then some (Basic.invalid result)
      else if atBodyStop scope.text result.scan.position stop then some result
      else let next := c.statement scope result
           if next.scan.position ≤ result.scan.position then some (Basic.invalid next)
           else implementation.loop c scope input stop fuel result.scan.position next := by
  rw [Body.loop]
  by_cases zero : result.scan.position = 0
  all_goals cases held : atBodyStop scope.text result.scan.position stop
  all_goals by_cases stalled : (c.statement scope result).scan.position ≤ result.scan.position
  all_goals simp +instances [implementation, Guard.eval, Position.eval, Ordinary.value, zero, held, stalled]

noncomputable def calls {file} (w : PhysicalWorkers) (p : OriginalBody file) : Ordinary.Calls :=
  OrdinaryScan.recursive w p (fun routine scope before => OrdinaryScan.read w p ⟨routine, scope, before⟩)

noncomputable def read {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Ordinary.Scope) (before : ApplicationScan)
    (stop : BodyStop) (saved : Nat := 0) := implementation.eval (calls w p) scope before stop (file.prefixBytes.length + 2) saved

private theorem loop_equal {file : OriginalFile} (lib : PhysicalLibrary) (p : OriginalBody file)
    (lengths : PhysicalLengths p) (scope : Ordinary.Scope) (input : ApplicationScan) (stop : BodyStop)
    (fuel : Nat) (saved : Nat) (s : ApplicationScan) (entry : PhysicalEntry lib.toPhysicalWorkers p scope s)
    (enough : file.prefixBytes.length + 1 - s.scan.position < fuel) :
    implementation.loop (calls lib.toPhysicalWorkers p) scope input stop fuel saved s =
      some (p.actual (.tailModel stop) scope s) := by
  induction fuel generalizing s saved with
  | zero => omega
  | succ fuel ih =>
    rw [iteration, p.tail_model_equation entry.place entry.entry stop, Ordinary.tail_eq]
    let next := p.actual .statement scope s
    have same : (calls lib.toPhysicalWorkers p).statement scope s = next :=
      OrdinaryScan.read_equal lib p lengths ⟨.statement, scope, s⟩ entry trivial
    change (if s.scan.position = 0 then _ else if atBodyStop scope.text s.scan.position stop then _ else
        if ((calls lib.toPhysicalWorkers p).statement scope s).scan.position ≤ s.scan.position then _ else _) =
      some (if s.scan.position = 0 then _ else if atBodyStop scope.text s.scan.position stop then _ else
        if next.scan.position ≤ s.scan.position then _ else _)
    rw [same]
    by_cases absent : s.scan.position = 0
    · rw [ite_eq_left absent, ite_eq_left absent]
    · rw [ite_eq_right absent, ite_eq_right absent]
      by_cases stopped : atBodyStop scope.text s.scan.position stop = true
      · rw [ite_eq_left stopped, ite_eq_left stopped]
      · rw [ite_eq_right stopped, ite_eq_right stopped]
        by_cases stalled : next.scan.position ≤ s.scan.position
        · rw [ite_eq_left stalled, ite_eq_left stalled]
          rfl
        · rw [ite_eq_right stalled, ite_eq_right stalled]
          have advanced := Nat.lt_of_not_ge stalled
          have positive : next.scan.position ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
          have original := p.actual_sound .statement scope s entry.place entry.entry trivial positive
          have flow := (Ordinary.native_workers p ⟨.statement, scope, s⟩ lib lengths entry trivial positive).1
          have entry' : PhysicalEntry lib.toPhysicalWorkers p scope next :=
            {entry with entry := original.returned.entry entry.place entry.entry, flow}
          have bound : next.scan.position ≤ file.prefixBytes.length + 1 := original.returned.bounded
          exact ih _ next entry' (by omega)

/-- The executable loop and the complete worker-backed ordinary tail return
the same scan, including when a statement fails or makes no progress. -/
theorem read_equal {file : OriginalFile} (lib : PhysicalLibrary) (p : OriginalBody file) (lengths : PhysicalLengths p)
    (scope : Ordinary.Scope) (before : ApplicationScan) (stop : BodyStop) (entry : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (saved : Nat := 0) : read lib.toPhysicalWorkers p scope before stop saved =
      some (OrdinaryScan.read lib.toPhysicalWorkers p ⟨.tail stop, scope, before⟩) := by
  rw [OrdinaryScan.read_equal lib p lengths ⟨.tail stop, scope, before⟩ entry trivial]
  change implementation.loop (calls lib.toPhysicalWorkers p) scope before stop (file.prefixBytes.length + 2) saved before =
    some (p.actual (.tail stop) scope before)
  rw [p.tail_equation]
  exact loop_equal lib p lengths scope before stop _ saved before entry (by omega)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.OrdinaryTailSource
