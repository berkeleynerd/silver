module

public import Silver.ProtectedToolProject
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.Interactive

/-- These are the three selectors in order after an empty sibling lookup.
A failed ordinary selection is the only path to input analysis. -/
structure Calls where
  nullMain : Source → Bool
  ordinary : Source → Bool
  analyze : Source → Bool × Bool

inductive Test
  | nullMain | ordinary | accepted | replies | neg (value : Test) | both (left right : Test)

structure Values where
  nullMain : Bool
  ordinary : Bool
  analysis : Bool × Bool

def Test.eval (v : Values) : Test → Bool
  | .nullMain => v.nullMain
  | .ordinary => v.ordinary
  | .accepted => v.analysis.1
  | .replies => v.analysis.2
  | .neg t => !(t.eval v)
  | .both l r => l.eval v && r.eval v

def Test.render : Test → List Char
  | .nullMain => driver_chars% "Null_Accepted"
  | .ordinary => driver_chars% "Output_Accepted"
  | .accepted => driver_chars% "Interactive.Accepted"
  | .replies => driver_chars% "Interactive.Uses_Output"
  | .neg t => driver_chars% "not " ++ t.render
  | .both l r => l.render ++ driver_chars% " and then " ++ r.render

structure Route where
  tryOrdinary : Test
  tryInput : Test
  enter : Test
  replies : Test

def route : Route := ⟨.neg .nullMain, .both (.neg .nullMain) (.neg .ordinary), .accepted, .replies⟩

inductive Result
  | previous (output : Bool)
  | rejected
  | input (usesOutput : Bool)
  deriving DecidableEq

def Route.eval (r : Route) (calls : Calls) (text : Source) : Result :=
  let first : Values := ⟨calls.nullMain text, false, (false, false)⟩
  let prior := {first with ordinary := r.tryOrdinary.eval first && calls.ordinary text}
  if r.tryInput.eval prior then
    let current := {prior with analysis := calls.analyze text}
    if r.enter.eval current then .input (r.replies.eval current) else .rejected
  else .previous prior.ordinary

theorem previous (calls : Calls) (text : Source) :
    route.eval calls text = .previous (!(calls.nullMain text) && calls.ordinary text) ↔
      (calls.nullMain text || calls.ordinary text) = true := by
  cases a : calls.nullMain text <;> cases b : calls.ordinary text <;>
    cases c : (calls.analyze text).1 <;> simp [Route.eval, route, Test.eval, a, b, c]

theorem selected (calls : Calls) (text : Source) (output : Bool) :
    route.eval calls text = .input output ↔
      calls.nullMain text = false ∧ calls.ordinary text = false ∧ calls.analyze text = (true, output) := by
  obtain ⟨ok, uses, h⟩ : ∃ ok uses, calls.analyze text = (ok, uses) :=
    ⟨(calls.analyze text).1, (calls.analyze text).2, rfl⟩
  cases a : calls.nullMain text <;> cases b : calls.ordinary text <;>
    cases ok <;> simp [Route.eval, route, Test.eval, a, b, h]

/-- The application and libraries are separate physical units. This job
has no package, configuration pragmas, argument input or user routines. -/
structure Job where
  main : String × Source
  replies : Bool
  libraries : List (String × String)
  project : String × String
  prove : String
  build : String

def prepare (host : Host) (text : Source) (uses : Bool) : Job :=
  ⟨("main.adb", text), uses, inputRuntime, ("program.gpr", gpr.interactive host),
    proofCommand.interactive host, buildCommand.interactive host⟩

theorem files (host : Host) (text : Source) (uses : Bool) :
    let unit := prepare host text uses
    unit.main = ("main.adb", text) ∧ unit.libraries =
      runtime ++ [("silver_io-input.ads", Source.inputSpec), ("silver_io-input.adb", Source.inputBody),
        ("silver_input_libc.ads", Source.inputLibcSpec)] ∧
    unit.project = ("program.gpr", (projectSources.interactive host ++ naming.interactive host) ++
      ("" ++ compiler.interactive host)) ∧
    unit.prove = proofCommand.interactive host ∧ unit.build = buildCommand.interactive host :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.Interactive
