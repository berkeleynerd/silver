module

public import Silver.ProtectedAliNativeEdges

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Why (Word)

set_option maxRecDepth 4096

def caseKind : Kind → Command
  | .unitRow => unitRow
  | .dependency => dependency
  | .version => version
  | .gg => gg
  | .direct | .locking => edge
  | .instance => singleton
  | .marker => reject
  | .other => skip.wrap (driver_chars% "null;") []

def branches : List Kind :=
  [.unitRow, .dependency, .version, .gg, .direct, .locking, .instance, .marker, .other]

def armSource (k : Kind) : Bytes :=
  match k with
  | .locking => []
  | _ =>
    let label := if k = .direct then kindName .direct +++ driver_chars% " | " +++ kindName .locking
      else kindName k
    let gap := if k = .marker ∨ k = .other then [' '] else nl 12
    nl 9 +++ driver_chars% "when " +++ label +++ driver_chars% " =>" +++ gap +++ (caseKind k).source

def consumeWord : Command :=
  let bump : Command :=
    (arm (driver_chars% "if ") ⟨driver_chars% "State.Field < Unknown + 8", fun _ p => decide (p.field < unknown + 8)⟩ [' ']
      (put (driver_chars% "State.Field") (fun p v => {p with field := v})
        ⟨driver_chars% "State.Field + 1", fun _ p => p.field + 1⟩) skip).wrap [] (driver_chars% " end if;")
  let start := fieldIs 1
  seqLine bump 6
    ⟨driver_chars% "if " +++ start.source +++ driver_chars% " then\n         " +++ first.source +++
      driver_chars% "\n         return;\n      end if;\n      case State.Kind is" +++
      branches.flatMap armSource +++ driver_chars% "\n      end case;",
     fun e p => if start.run e p then first.run e p else (caseKind p.kind).run e p⟩

def consume (unit : Job) (main : Bool) (p : Parser) (word : Bytes) : Option Parser :=
  consumeWord.run ⟨unit, main, capture word⟩ p

theorem consume_eq (unit main p w) :
    consume unit main p w =
      let e : Input := ⟨unit, main, capture w⟩
      let q := {p with field := increment p.field}
      if q.field = 1 then first.run e q else (caseKind p.kind).run e q := by
  change ((if decide (p.field < unknown + 8) then some {p with field := p.field + 1} else some p).bind
    (fun q => if decide (q.field = 1) then first.run ⟨unit, main, capture w⟩ q else (caseKind q.kind).run ⟨unit, main, capture w⟩ q)) = _
  simp only [increment, decide_eq_true_eq]
  split <;> rfl

def checkLine : Kind → Fragment (Parser → Bool)
  | .unitRow => ⟨driver_chars% "State.Field >= 4", fun p => decide (4 ≤ p.field)⟩
  | .dependency => ⟨driver_chars% "not State.Selected_Dependency or else State.Field = 5",
      fun p => !p.selected || decide (p.field = 5)⟩
  | .version | .instance => ⟨driver_chars% "State.Field = 4", fun p => decide (p.field = 4)⟩
  | .gg => ⟨driver_chars% "False", fun _ => false⟩
  | .direct => ⟨driver_chars% "State.Field >= 4 and then State.Expected = State.Edges",
      fun p => decide (4 ≤ p.field ∧ p.expected = p.edges)⟩
  | .locking => ⟨driver_chars% "State.Field = 5", fun p => decide (p.field = 5)⟩
  | .marker => ⟨driver_chars% "State.Field = 2", fun p => decide (p.field = 2)⟩
  | .other => ⟨driver_chars% "True", fun _ => true⟩

def setPhase : Fragment (Parser → Parser) :=
  let graph : Fragment (Parser → Parser) :=
    ⟨driver_chars% "State.Section := Graph;", fun p => {p with data.phase := .graph}⟩
  let finish : Fragment (Parser → Parser) :=
    ⟨driver_chars% "State.Section := Finished;", fun p => {p with data.phase := .finished}⟩
  ⟨driver_chars% "if State.Kind = " +++ kindName .version +++ driver_chars% " then " +++ graph.source +++
   driver_chars% "\n      elsif State.Kind = " +++ kindName .marker +++ driver_chars% " then " +++ finish.source +++
   driver_chars% "\n      end if;",
   fun p => if p.kind = .version then graph.run p else if p.kind = .marker then finish.run p else p⟩

def clearRow : Fragment (Parser → Parser) :=
  let resets : List (Fragment (Parser → Parser)) :=
    [⟨driver_chars% "State.Field := 0;", fun p => {p with field := 0}⟩,
     ⟨driver_chars% "State.Kind := Other;", fun p => {p with kind := .other}⟩,
     ⟨driver_chars% "State.Expected := 0;", fun p => {p with expected := 0}⟩,
     ⟨driver_chars% "State.Edges := 0;", fun p => {p with edges := 0}⟩,
     ⟨driver_chars% "State.Targets := (others => False);", fun p => {p with targets := []}⟩,
     ⟨driver_chars% "State.Selected_Dependency := False;", fun p => {p with selected := false}⟩]
  ⟨resets.flatMap (fun r => nl 6 +++ r.source), fun p => resets.foldl (fun q r => r.run q) p⟩

def endLine : Fragment (Parser → Option Parser) :=
  let test : Fragment (Parser → Bool) :=
    ⟨driver_chars% "(case State.Kind is" +++ branches.flatMap (fun k =>
      nl 9 +++ driver_chars% "when " +++ kindName k +++ driver_chars% " => " +++
      (checkLine k).source +++ (if k = .other then [')'] else [','])),
     fun p => (checkLine p.kind).run p⟩
  ⟨driver_chars% "if State.Field = 0 then return; end if;\n      State.Good := State.Good and then " +++
    test.source +++ [';'] +++ nl 6 +++ setPhase.source +++ clearRow.source,
   fun p => if p.field = 0 then some p else if test.run p then some (clearRow.run (setPhase.run p)) else none⟩

theorem endLine_eq (p : Parser) :
    endLine.run p = if p.field = 0 then some p else
      if (checkLine p.kind).run p then some (boundary (setPhase.run p).data) else none := by rfl

def line (u : Job) (m : Bool) (d : Data) (ws : Line) : Option Parser :=
  (ws.foldlM (consume u m) (boundary d)).bind endLine.run

/-- Line results include the entire parser, with all six cleared fields.
Thus chaining these facts never assumes that the next line starts clean. -/
inductive Runs (u : Job) (m : Bool) : Data → List Line → Data → Prop
  | nil {d} : Runs u m d [] d
  | cons {d e f w ws} : line u m d w = some (boundary e) →
      Runs u m e ws f → Runs u m d (w :: ws) f

theorem Runs.append {u m d e f ws xs}
    (a : Runs u m d ws e) (b : Runs u m e xs f) : Runs u m d (ws ++ xs) f := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
