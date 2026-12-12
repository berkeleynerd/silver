module

public import Silver.ApplicationPackageDeclarationsSignatureSimulation
public import Silver.ProtectedSpecification
public import Silver.ApplicationNativeLoopFacts

@[expose] public section

namespace Silver.ApplicationPackageDeclarations.SignatureNative.Current
open Compose ApplicationNative Control ApplicationPackageProcedure

set_option backward.dsimp.instances true
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev Fresh := Source → PackageBindings.Metadata → PackageBindings.NameSpan → Bool → Bool

/-- The actual primitive receives the explicit protected-member argument.
The ordinary three-argument entry is used only as a semantic reference below. -/
def functions (calls : Calls) (fresh : Fresh) : ApplicationNative.Calls Function
  | _, .scopedFresh => fresh
  | ty, fn => calls.get ty fn

def selected (calls : Calls) (fresh : Fresh) (member : Bool) : Calls :=
  {calls with base := {calls.base with fresh := fun text info name => fresh text info name member}}

def protectedMember : E .truth := .variable "protected_member"

def newItem : S := .list [
  returnIf (.orElse (.eq routineCount (.function .maxRoutines))
    (.not (call4 .scopedFresh text info.expression name protectedMember))),
  .assign routineId (inc routineCount),
  .assign item (.recordDefault .routine),
  .assign (.field .routineKind item) (.group (.ite (present functionEnd) (.routineKind .function) (.routineKind .procedure))),
  .assign (.field .routineSpecName item) name,
  .assign (.field .routineSpecFirst item) original ]

def entry : S := .list [
  .assign header .invalidState,
  returnIf (.orElse (.orElse (.orElse (empty original)
    (.group (.andThen (empty functionEnd) (empty procedureEnd)))) (empty nameFirst)) (.le nameAfter nameFirst)),
  .choose completing completeItem newItem,
  .assign header (.update outer (.more .statePosition nameAfter (.more .statePure (.truth true)
    (.one .stateHiding (call4 .hide text (.field .stateHiding outer) nameFirst nameAfter))))),
  .assign opened (take position.expression (.symbol "(")) ]

def body : Control.Body Function := {SignatureNative.body with entry := entry}

def scope : Scope := SignatureNative.scope ++ [(.truth, "protected_member")]

structure CheckedTree : Prop where
  formed : body.wellFormed functionNames = true
  bodyScopes : body.scoped scope ["info", "header"] = true
  named : body.namedCorrect (fun _ => []) = true

theorem checked_tree : CheckedTree := by constructor <;> decide +kernel

def inputLocals (prior : Locals) (source : Source) (outer : ParserState) (info : PackageBindings.Metadata)
    (completing member : Bool) : Locals :=
  (SignatureNative.inputLocals prior source outer info completing).set .truth "protected_member" member

/-- Specializing the reference freshness callback is exact at the only call
site which reads this mode. No result, metadata or scratch cells are projected away. -/
theorem entry_equal (calls : Calls) (fresh : Fresh) (procedures : ProcedureCalls) (backing : Backing)
    (store : Locals) (next returned exited : Locals → α) :
    entry.eval (functions calls fresh) procedures backing store next returned exited =
      SignatureNative.entry.eval (selected calls fresh (store .truth "protected_member")).get
        procedures backing store next returned exited := by
  unfold entry newItem SignatureNative.entry SignatureNative.newItem completeItem selected
  dsimp only [functions]
  signature_values
  signature_lookups
  rfl

theorem declarations_equal (calls : Calls) (fresh : Fresh) (member : Bool) (prior : Locals) :
    SignatureNative.body.declarations.foldl (Declaration.eval (functions calls fresh)) prior =
      SignatureNative.body.declarations.foldl (Declaration.eval (selected calls fresh member).get) prior := by
  dsimp only [SignatureNative.body]
  signature_values
  dsimp only [functions, selected, Calls.get]

private theorem eval_list_append (functions : ApplicationNative.Calls Function) (procedures : ProcedureCalls)
    (backing : Backing) (left right : List S) (store : Locals) (next returned exited : Locals → α) :
    (Statement.list (left ++ right)).eval functions procedures backing store next returned exited =
      (Statement.list left).eval functions procedures backing store
        (fun current => (Statement.list right).eval functions procedures backing current next returned exited)
        returned exited := by
  induction left generalizing store with
  | nil => rfl
  | cons item rest ih =>
    exact congrArg (fun cont => item.eval functions procedures backing store cont returned exited)
      (funext (fun current => ih current))

private theorem eval_list_three (functions : ApplicationNative.Calls Function) (procedures : ProcedureCalls)
    (backing : Backing) (a b c : S) (store : Locals) (next returned exited : Locals → α) :
    (Statement.list [a, b, c]).eval functions procedures backing store next returned exited =
      a.eval functions procedures backing store
        (fun x => b.eval functions procedures backing x
          (fun y => c.eval functions procedures backing y next returned exited) returned exited) returned exited := rfl

private theorem selectFormal_equal (calls : Calls) (fresh : Fresh) (member : Bool)
    (procedures : ProcedureCalls) (backing : Backing) (store : Locals) (next returned exited : Locals → α) :
    (Statement.list selectFormalCommands).eval (functions calls fresh) procedures backing store next returned exited =
      (Statement.list selectFormalCommands).eval (selected calls fresh member).get procedures backing store next returned exited := by
  unfold selectFormalCommands invariants selectSlot
  signature_values
  dsimp only [functions, selected, Calls.get]

private theorem hideFormal_equal (calls : Calls) (fresh : Fresh) (member : Bool)
    (procedures : ProcedureCalls) (backing : Backing) (store : Locals) (next returned exited : Locals → α) :
    (Statement.list hideFormalCommands).eval (functions calls fresh) procedures backing store next returned exited =
      (Statement.list hideFormalCommands).eval (selected calls fresh member).get procedures backing store next returned exited := by
  unfold hideFormalCommands duplicate environmentAssertions
  signature_values
  dsimp only [functions, selected, Calls.get]

private theorem readMode_equal (calls : Calls) (fresh : Fresh) (member : Bool)
    (procedures : ProcedureCalls) (backing : Backing) (store : Locals) (next returned exited : Locals → α) :
    readMode.eval (functions calls fresh) procedures backing store next returned exited =
      readMode.eval (selected calls fresh member).get procedures backing store next returned exited := by
  unfold readMode
  signature_values
  dsimp only [functions, selected, Calls.get]

private theorem storeParameter_equal (calls : Calls) (fresh : Fresh) (member : Bool)
    (procedures : ProcedureCalls) (backing : Backing) (store : Locals) (next returned exited : Locals → α) :
    storeParameter.eval (functions calls fresh) procedures backing store next returned exited =
      storeParameter.eval (selected calls fresh member).get procedures backing store next returned exited := by
  unfold storeParameter completeParameter newParameter environmentAssertions
  signature_values
  dsimp only [functions, selected, Calls.get]

private theorem endParameter_equal (calls : Calls) (fresh : Fresh) (member : Bool)
    (procedures : ProcedureCalls) (backing : Backing) (store : Locals) (next returned exited : Locals → α) :
    endParameter.eval (functions calls fresh) procedures backing store next returned exited =
      endParameter.eval (selected calls fresh member).get procedures backing store next returned exited := by
  unfold endParameter
  signature_values
  dsimp only [functions, selected, Calls.get]

theorem iteration_equal (calls : Calls) (fresh : Fresh) (member : Bool)
    (procedures : ProcedureCalls) (backing : Backing) (store : Locals) (next returned exited : Locals → α) :
    iteration.eval (functions calls fresh) procedures backing store next returned exited =
      iteration.eval (selected calls fresh member).get procedures backing store next returned exited := by
  simp only [iteration, eval_list_append, eval_list_three,
    selectFormal_equal calls fresh member, hideFormal_equal calls fresh member,
    readMode_equal calls fresh member, storeParameter_equal calls fresh member, endParameter_equal calls fresh member]

theorem finish_equal (calls : Calls) (fresh : Fresh) (member : Bool)
    (procedures : ProcedureCalls) (backing : Backing) (store : Locals) (next returned exited : Locals → α) :
    finish.eval (functions calls fresh) procedures backing store next returned exited =
      finish.eval (selected calls fresh member).get procedures backing store next returned exited := by
  unfold finish resultType
  signature_values
  dsimp only [functions, selected, Calls.get]

end Silver.ApplicationPackageDeclarations.SignatureNative.Current
