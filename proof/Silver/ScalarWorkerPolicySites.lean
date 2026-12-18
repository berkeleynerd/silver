module

public import Silver.StaticTaskReader
public meta import Silver.ProtectedToolLiterals

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report
open PackageBindings StaticTasks.Reader

/-- The additional physical offsets stored on the computing declaration.
The worker's existing object and selector identify the entry. -/
structure Sites where
  request : NameSpan := {}
  candidate : NameSpan := {}
  takeActual : NameSpan := {}
  assignmentTarget : NameSpan := {}
  functionName : NameSpan := {}
  functionActual : NameSpan := {}
  publishObject : NameSpan := {}
  publishName : NameSpan := {}
  publishActual : NameSpan := {}
  deriving DecidableEq, Repr

structure Source where
  info : Metadata
  first : Worker
  second : Worker
  sites : Sites
  workerFirst : Bool

def Source.ofWorkers (info : Metadata) (feeder worker : Worker) (sites : Sites)
    (workerFirst : Bool) : Source :=
  ⟨info, if workerFirst then worker else feeder, if workerFirst then feeder else worker,
    sites, workerFirst⟩

def Source.task (s : Source) (first : Bool) := if first then s.first else s.second
def Source.worker (s : Source) := s.task s.workerFirst
def Source.feeder (s : Source) := s.task (!s.workerFirst)

@[simp] theorem worker_ofWorkers (info : Metadata) (f w : Worker) (sites : Sites) (b : Bool) :
    (Source.ofWorkers info f w sites b).worker = w := by cases b <;> rfl
@[simp] theorem feeder_ofWorkers (info : Metadata) (f w : Worker) (sites : Sites) (b : Bool) :
    (Source.ofWorkers info f w sites b).feeder = f := by cases b <;> rfl

/-- Ordinals in the shared routine and formal pools. The function is a
distinct entity despite following the three protected procedures. -/
structure Recipe where
  tasks : Nat
  actions : Nat
  routines : Nat
  formals : Nat
  take : Nat
  publish : Nat
  helper : Nat
  output : Nat
  argument : Nat

def recipe : Recipe := ⟨2, 3, 4, 3, 2, 3, 4, 1, 3⟩

def Recipe.accepts (r : Recipe) (s : Source) : Bool :=
  decide (s.info.protectedRoutineCount = r.actions ∧ s.info.routines.length = r.routines ∧
    s.info.parameters.length = r.formals ∧
    (s.info.routineAt r.helper).kind = .function ∧
    (s.info.routineAt r.helper).count = 1 ∧
    (s.info.routineAt r.helper).formalFirst = r.argument ∧
    (s.info.routineAt r.helper).mayRead = emptyStateSet ∧
    (s.info.routineAt r.helper).mayWrite = emptyStateSet ∧
    (s.info.parameterAt r.output).mode = .output ∧
    (s.info.parameterAt 2).mode = .input ∧
    (s.info.parameterAt r.argument).mode = .input ∧
    s.worker.target = r.take ∧ s.feeder.target = 1 ∧
    s.worker.timing = {} ∧ s.feeder.timing = {})

theorem role_order (s : Source) (ok : recipe.accepts s = true) (first : Bool) :
    (s.task first).target = (if first = s.workerFirst then 2 else 1) := by
  have roles : s.worker.target = 2 ∧ s.feeder.target = 1 := by
    unfold Recipe.accepts at ok
    have checked := of_decide_eq_true ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, take, feed, _⟩ := checked
    exact ⟨take, feed⟩
  unfold Source.worker Source.feeder at roles
  cases first <;> cases h : s.workerFirst <;> rw [h] at roles <;> first | exact roles.1 | exact roles.2

def hasScalar (workers actions : Nat) : Bool := decide (workers ≠ 0 ∧ actions = recipe.actions)

/-- The branch is selected on the source inventory before inspecting
any report. Failure of the scalar branch cannot retry another policy. -/
def dispatch (workers actions : Nat) (ordinary scalar : Bool) : Bool :=
  if hasScalar workers actions then scalar else ordinary

theorem scalar_only (ordinary scalar : Bool) : dispatch 2 3 ordinary scalar = scalar := rfl
theorem other_only (workers actions : Nat) (small : actions ≤ 2) (ordinary scalar : Bool) :
    dispatch workers actions ordinary scalar = ordinary := by
  simp [dispatch, hasScalar, recipe, show actions ≠ 3 by omega]

namespace Native

inductive Field
  | completion | request | candidate | object | operation | takeActual
  | assignmentTarget | functionName | functionActual | publishObject | publishName
  | publishActual | closing | singleton | functionDecl | publishDecl

def Field.read (info : Metadata) (w : Worker) (s : Sites) : Field → NameSpan
  | .completion => w.completion
  | .request => s.request
  | .candidate => s.candidate
  | .object => w.objectName
  | .operation => w.operationName
  | .takeActual => s.takeActual
  | .assignmentTarget => s.assignmentTarget
  | .functionName => s.functionName
  | .functionActual => s.functionActual
  | .publishObject => s.publishObject
  | .publishName => s.publishName
  | .publishActual => s.publishActual
  | .closing => w.closing
  | .singleton => info.protectedObject
  | .functionDecl => (info.routineAt 4).specName
  | .publishDecl => (info.routineAt 3).specName

def Field.label : Field → List Char
  | .completion => driver_chars% "W.Completion"
  | .request => driver_chars% "S.Request"
  | .candidate => driver_chars% "S.Candidate"
  | .object => driver_chars% "W.Object_Name"
  | .operation => driver_chars% "W.Operation_Name"
  | .takeActual => driver_chars% "S.Take_Actual"
  | .assignmentTarget => driver_chars% "S.Assignment_Target"
  | .functionName => driver_chars% "S.Function_Name"
  | .functionActual => driver_chars% "S.Function_Actual"
  | .publishObject => driver_chars% "S.Publish_Object"
  | .publishName => driver_chars% "S.Publish_Name"
  | .publishActual => driver_chars% "S.Publish_Actual"
  | .closing => driver_chars% "W.Closing"
  | .singleton => driver_chars% "Item.Protected_Object"
  | .functionDecl => driver_chars% "Item.Routines (4).Name"
  | .publishDecl => driver_chars% "Item.Routines (3).Name"

inductive Test | ordered (a b : Field) | name (negate : Bool) (a b : Field)

def tests : List Test :=
  [.ordered .completion .request, .ordered .request .candidate, .ordered .candidate .object,
   .ordered .operation .takeActual, .ordered .takeActual .assignmentTarget,
   .ordered .assignmentTarget .functionName, .ordered .functionName .functionActual,
   .ordered .functionActual .publishObject, .ordered .publishObject .publishName,
   .ordered .publishName .publishActual, .ordered .publishActual .closing,
   .name true .request .candidate, .name false .takeActual .request,
   .name false .assignmentTarget .candidate, .name false .functionName .functionDecl,
   .name false .functionActual .request, .name false .publishObject .singleton,
   .name false .publishName .publishDecl, .name false .publishActual .candidate]

def Test.render : Test → List Char
  | .ordered a b => a.label ++ driver_chars% ".After <= " ++ b.label ++ driver_chars% ".First"
  | .name neg a b => (if neg then driver_chars% "not " else []) ++
      driver_chars% "Packages.Same_Name (Source, " ++ a.label ++ driver_chars% ", " ++ b.label ++ [')']

def Test.eval (text : Text) (get : Field → NameSpan) : Test → Bool
  | .ordered a b => decide ((get a).after ≤ (get b).first)
  | .name neg a b => sameName text (get a) (get b) != neg

def validSites (text : Text) (info : Metadata) (w : Worker) (sites : Sites) : Bool :=
  if w.timing ≠ {} then false else
  if w.target = 1 then decide (sites = {}) else
  decide (w.target = 2) && tests.all (Test.eval text (Field.read info w sites))

def renderSites :=
  driver_chars% r###"   --  Identify the two private destinations and the three ordered calls
   --  independently of the producer's unordered direct-call set.
   function Valid_Sites
     (Source : String; Item : Context; W : Tasks.Worker) return Boolean
     with Global => null
   is
      S : Tasks.Scalar_Sites renames W.Scalar;
   begin
      if W.Timing /= Tasks.Periodic_Sites'(others => <>) then return False; end if;
      if W.Target = 1 then return S = Tasks.Scalar_Sites'(others => <>); end if;
      return W.Target = 2"### ++
    ((tests.map fun t => driver_chars% "\n        and then " ++ t.render).flatten) ++
    driver_chars% ";\n   end Valid_Sites;"

end Native

/-- The order facts here spell out the exact destination, source and
target of each site. The two selectors of the first call are checked by
the shared Valid_Worker predicate. -/
def Source.Ordered (s : Source) (text : Text) : Prop :=
  let w := s.worker
  let p := s.sites
  w.completion.after ≤ p.request.first ∧ p.request.after ≤ p.candidate.first ∧
  p.candidate.after ≤ w.objectName.first ∧ w.operationName.after ≤ p.takeActual.first ∧
  p.takeActual.after ≤ p.assignmentTarget.first ∧ p.assignmentTarget.after ≤ p.functionName.first ∧
  p.functionName.after ≤ p.functionActual.first ∧ p.functionActual.after ≤ p.publishObject.first ∧
  p.publishObject.after ≤ p.publishName.first ∧ p.publishName.after ≤ p.publishActual.first ∧
  p.publishActual.after ≤ w.closing.first ∧ sameName text p.request p.candidate = false ∧
  sameName text p.takeActual p.request = true ∧ sameName text p.assignmentTarget p.candidate = true ∧
  sameName text p.functionName (s.info.routineAt 4).specName = true ∧
  sameName text p.functionActual p.request = true ∧
  sameName text p.publishObject s.info.protectedObject = true ∧
  sameName text p.publishName (s.info.routineAt 3).specName = true ∧
  sameName text p.publishActual p.candidate = true

def Native.Test.holds (text : Text) (get : Native.Field → NameSpan) : Native.Test → Prop
  | .ordered a b => (get a).after ≤ (get b).first
  | .name neg a b => sameName text (get a) (get b) = !neg

theorem Native.Test.equivalent (text : Text) (get : Native.Field → NameSpan) (t : Native.Test) :
    Native.Test.eval text get t = true ↔ Native.Test.holds text get t := by
  cases t with
  | ordered a b =>
    change decide ((get a).after ≤ (get b).first) = true ↔ (get a).after ≤ (get b).first
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  | name b a c => cases b <;> simp [Native.Test.eval, Native.Test.holds]

theorem ordered_iff (s : Source) (text : Text) (target : s.worker.target = 2)
    (plain : s.worker.timing = {}) :
    Native.validSites text s.info s.worker s.sites = true ↔ s.Ordered text := by
  simp [Native.validSites, plain, target, Native.tests, Native.Test.equivalent, Native.Field.read,
    Native.Test.holds, Source.Ordered]

theorem feeder_iff (s : Source) (text : Text) (target : s.feeder.target = 1)
    (plain : s.feeder.timing = {}) (actual : Sites) :
    Native.validSites text s.info s.feeder actual = true ↔ actual = {} := by
  simp [Native.validSites, plain, target]

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report
