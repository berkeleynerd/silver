module

public import Silver.PackageRoutineSafety

@[expose] public section

namespace Silver.Packages.WorldWitness
open ScalarFunctions (Frame)
open ScalarProcedures (World)

/-- The callee's first two Boolean slots are an input and an output. Its third
slot names the first persistent Boolean. -/
def calleeLayout : FrameLayout :=
  ⟨.local, fun index => match index with
    | 0 | 1 | 2 => .local index
    | n + 3 => .global (n + 1)⟩

def callee : RoutineDefinition :=
  { signature := .procedure ⟨[⟨.input, .boolean⟩, ⟨.output, .boolean⟩]⟩
    inputs := [⟨.boolean 1, .boolean⟩]
    initializers := [
      { target := .boolean 2
        domain := .boolean
        value := .boolean (.booleanLiteral false)
        layout := calleeLayout }]
    layout := calleeLayout
    body := [.booleanAssign ⟨3, .booleanName 1⟩,
      .choice .inputValid [.booleanAssign ⟨2, .booleanLiteral true⟩]
        [.booleanAssign ⟨2, .booleanLiteral false⟩]]
    results := [.boolean (.booleanName 2)] }

/-- The caller writes validity directly, passes its negation as a Boolean
expression and copies the callee's output into a different persistent cell. -/
def caller : RoutineDefinition :=
  { signature := .procedure ⟨[]⟩
    inputs := []
    initializers := []
    layout := ⟨.local, .global⟩
    body := [.booleanAssign ⟨3, .inputValid⟩,
      .procedureCall ⟨1, [.value (.boolean (.negated .inputValid)), .target (.boolean 2)]⟩]
    results := [] }

def initial (valid : Bool) : Frame :=
  ⟨Integer.emptyStore, fun index => if index = 1 then valid else !valid⟩

def observed (frame : Frame) : List Bool :=
  [frame.booleans 1, frame.booleans 2, frame.booleans 3, frame.booleans 4]

def expected (valid : Bool) : List Bool := [!valid, valid, valid, !valid]

/-- Both worlds force changes to the first three cells. The fourth witnesses
preservation of a persistent cell outside either routine's writes. -/
theorem nested_execution (input : Source) (valid : Bool) :
    let world : World := ⟨input, valid⟩
    let earlier := SharedEnvironment.empty.append callee
    let globals := initial valid
    observed ((earlier.append caller).procedures 2 world globals []).1 = expected valid ∧
    (caller.checkedExecute earlier world globals []).map (fun result => observed result.1) =
      some (expected valid) ∧
    (callee.checkedExecute .empty world globals [.boolean (!valid)]).map Prod.snd =
      some [.boolean valid] ∧
    (((buildLibrary [callee, caller]).bind (fun library => library.procedureAt 2)).bind
      (fun entry => entry.run world globals [])).map (fun result => observed result.1) =
      some (expected valid) := by
  cases valid <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

end Silver.Packages.WorldWitness
