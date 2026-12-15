module

public import Silver.ProtectedSpecificationExecution
public import Silver.ApplicationPackageDeclarationsControl

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative
open Compose PackageBindings ApplicationNative ApplicationPackageDeclarations Control ApplicationPackageNames
open ApplicationPackageProcedure (ProcedureCalls)

inductive Fn : Ty → Type
  | skip : Fn (.arrow .source (.arrow .number .number))
  | afterName : Fn (.arrow .source (.arrow .number .number))
  | word : Fn (.arrow .source (.arrow .number (.arrow .spelling .number)))
  | take : Fn (.arrow .source (.arrow .number (.arrow .token .number)))
  | fresh : Fn (.arrow .source (.arrow .metadata (.arrow .nameSpan .truth)))
  | valid : Fn (.arrow .source (.arrow .state .truth))
  | validName : Fn (.arrow .source (.arrow .nameSpan .truth))
  | same : Fn (.arrow .source (.arrow .nameSpan (.arrow .nameSpan .truth)))
  | hide : Fn (.arrow .source (.arrow .hiding (.arrow .number (.arrow .number .hiding))))
  | hideOuter : Fn (.arrow .source (.arrow .state (.arrow .metadata (.arrow .nameSpan .state))))
  | object : Fn (.arrow .source (.arrow .state (.arrow .metadata (.arrow .truth .objectResult))))
  | hiddenOuter : Fn (.arrow .source (.arrow .state .hiding))
  | componentLiteral : Fn (.arrow .source (.arrow .hiding (.arrow .objectResult .truth)))
  | cell : Fn (.arrow .objectResult .stateDeclaration)
  | noName : Fn .nameSpan
  | maximum : Fn .number

def names : FunctionNames Fn
  | _, .skip => ["skip_at"] | _, .afterName => ["name_after"]
  | _, .word => ["package_word"] | _, .take => ["take_token"]
  | _, .fresh => ["package_name_fresh"] | _, .valid => ["valid_state"]
  | _, .validName => ["packages", ".", "valid_name"] | _, .same => ["packages", ".", "same_name"]
  | _, .hide => ["hide_name"] | _, .hideOuter => ["hide_outer"] | _, .object => ["package_object_at"]
  | _, .hiddenOuter => ["hidden_outer"]
  | _, .componentLiteral => ["component_literal"] | _, .cell => ["state_declaration"]
  | _, .noName => ["packages", ".", "no_name"] | _, .maximum => ["packages", ".", "max_states"]

/-- The source supplies the protected-component association while the local
and catalogue arguments take their declared defaults. -/
def parameters : FunctionParameters Fn
  | _, .object => ["text", "frame", "info", "protected_component"]
  | _, _ => []

def functions (reader : BooleanElaboration.Native.Reader) : Calls Fn
  | _, .skip => skipAt | _, .afterName => Compose.nameAfter | _, .word => packageWord | _, .take => tokenAfter
  | _, .fresh => packageNameFresh | _, .valid => ApplicationPackageFrames.stateValid
  | _, .validName => fun s => PackageBindings.validName (metadataText s)
  | _, .same => fun s => sameName (metadataText s)
  | _, .hide => hideName | _, .hideOuter => ApplicationPackageFrames.hideOuter
  | _, .object => fun s frame info member =>
      if member then readComponent reader s frame info else objectStep (modelObjectCalls reader) s frame info false
  | _, .hiddenOuter => Compose.hiddenOuter
  | _, .componentLiteral => Specification.componentLiteral | _, .cell => ApplicationPackageBodies.stateDeclaration
  | _, .noName => {} | _, .maximum => maxStates

abbrev E := Expr Fn
abbrev P := Place Fn
abbrev S := Statement Fn

def text : E .source := .variable "text"
def outer : P .state := .variable "outer"
def inner : P .state := .variable "inner"
def nextFrame : P .state := .variable "next"
def object : P .objectResult := .variable "object"
def info : P .metadata := .variable "info"
def before : P .number := .variable "before"
def endFirst : P .number := .variable "end_first"
def endAfter : P .number := .variable "end_after"
def first : E .number := .variable "first"
def last : E .number := .variable "last"
def name : E .nameSpan := .variable "name"
def item : E .nameSpan := .variable "item"
def pos (frame : P .state) : P .number := .field .statePosition frame
def count : E .number := .field .stateCount info.expression
def routineCount : E .number := .field .routineCount info.expression
def protectedName : P .nameSpan := .field .protectedObject info
def closingName : P .nameSpan := .field .protectedSpecEnd info
def take (cursor : E .number) (token : ShellToken) : E .number := call3 .take text cursor (.token token)
def word (cursor : E .number) (spelling : String) : E .number := call3 .word text cursor (.word spelling)
def rejected : S := .sequence (.assign outer .invalidState) .returned
def rejectIf (condition : E .truth) : S := .choose condition rejected .nothing

def declarations : List (Declaration Fn) := [
  constant .number "first" ["literal_position"] (call2 .skip text (word (pos outer).expression "protected")),
  constant .number "last" ["literal_position"] (call2 .afterName text first),
  constant .nameSpan "name" ["packages", ".", "name_span"] (.nameSpan first last),
  localDeclaration .state "inner" ["parser_state"] ["next"],
  localDeclaration .objectResult "object" ["package_object_result"],
  localDeclaration .number "before" ["literal_position"] ["end_first", "end_after"] ]

def enter : S := .list [
  rejectIf (.orElse (.orElse (.orElse (.nameNe protectedName.expression (.function .noName))
    (.ne count (.number 0))) (.ne routineCount (.number 0))) (.not (call3 .fresh text info.expression name))),
  .assign protectedName name,
  .assign (.field .stateHiding outer) (call4 .hide text (.field .stateHiding outer.expression) first last),
  .assign inner (.update outer.expression (.one .statePosition (take last (.word "is")))) ]

def annotations : S := .list [
  .annotate (.invariant (.andThen (call2 .valid text inner.expression) (.gt (pos inner).expression (pos outer).expression))),
  .annotate (.stableUnits info.expression),
  .annotate (.increases (pos inner).expression) ]

def membersGuard : E .truth := .andThen (.ne (pos inner).expression (.number 0))
  (.eq (word (pos inner).expression "private") (.number 0))

def member : S := .list [
  annotations, .assign before (pos inner).expression,
  .call (.memberSignature text inner.expression info nextFrame),
  rejectIf (.orElse (.le (pos nextFrame).expression before.expression) (.eq routineCount (.number 0))),
  .assign (.field .protectedRoutineCount info) routineCount,
  .block [constant .nameSpan "item" ["packages", ".", "name_span"]
    (.field .routineSpecName (.index .routine info.expression routineCount))]
    (.list [rejectIf (.not (call2 .validName text item)),
      .assign inner (call4 .hideOuter text inner.expression info.expression item),
      rejectIf (.eq (pos inner).expression (.number 0))]),
  .assign (pos inner) (pos nextFrame).expression ]

def privatePart : S := .list [
  .assign (pos inner) (word (pos inner).expression "private"),
  rejectIf (.orElse (.eq routineCount (.number 0)) (.eq (pos inner).expression (.number 0))) ]

def componentsGuard : E .truth := .eq (take (pos inner).expression (.word "end")) (.number 0)

def component : S := .list [
  annotations, rejectIf (.eq count (.function .maximum)),
  .assign before (pos inner).expression,
  .assign object (.namedApp "protected_component" (call3 .object text inner.expression info.expression) (.truth true)),
  rejectIf (.orElse (.orElse (.le (.field .statePosition (.field .objectFrame object.expression)) before.expression)
    (.field .objectConstantObject object.expression))
    (.not (call3 .componentLiteral text (call2 .hiddenOuter text inner.expression) object.expression))),
  .resize .states info (.add count (.number 1)),
  .assign (.field .protectedStateCount info) count,
  .assign (.index .state info count) (.app (.function .cell) object.expression),
  .assign inner (.field .objectFrame object.expression) ]

def finish : S := .list [
  .assign endFirst (call2 .skip text (take (pos inner).expression (.word "end"))),
  .assign endAfter (call2 .afterName text endFirst.expression),
  .assign closingName (.nameSpan endFirst.expression endAfter.expression),
  .assign before (take endAfter.expression (.symbol ";")),
  .choose (.orElse (.orElse (.orElse (.orElse (.orElse (.orElse
    (.nameNe protectedName.expression name) (.not (call3 .same text name closingName.expression)))
    (.le before.expression (pos outer).expression)) (.eq (.field .protectedStateCount info.expression) (.number 0)))
    (.ne (.field .protectedStateCount info.expression) count)) (.eq (.field .protectedRoutineCount info.expression) (.number 0)))
    (.ne (.field .protectedRoutineCount info.expression) routineCount))
    (.assign outer .invalidState) (.assign (pos outer) before.expression) ]

/-- The native helper has two sequential while loops. Each step executes the
body under the original guard and passes through any early procedure return. -/
structure Procedure where
  locals : List (Declaration Fn)
  entry : S
  membersTest : E .truth
  members : S
  middle : S
  componentsTest : E .truth
  components : S
  footer : S

def procedure : Procedure := ⟨declarations, enter, membersGuard, member, privatePart, componentsGuard, component, finish⟩

def Procedure.render (body : Procedure) : List String :=
  let loopTokens := fun (guard : E .truth) (iteration : S) =>
    ["while"] ++ guard.render names ++ ["loop"] ++ iteration.render names ++ ["end", "loop", ";"]
  body.locals.flatMap (Declaration.render names) ++ ["begin"] ++ body.entry.render names ++
    loopTokens body.membersTest body.members ++ body.middle.render names ++
    loopTokens body.componentsTest body.components ++ body.footer.render names ++ ["end", "protected_spec_at", ";"]

def whileStep (calls : Calls Fn) (procedures : ProcedureCalls) (backing : Backing)
    (test : E .truth) (iteration : S) (store : Locals) : Transfer :=
  if test.eval calls store then iteration.step calls procedures backing store else .exited store

def whileExec (calls : Calls Fn) (procedures : ProcedureCalls) (backing : Backing)
    (test : E .truth) (iteration : S) (next done_ : Locals → Prop) (store : Locals) : Prop :=
  ∃ result, LoopExec (whileStep calls procedures backing test iteration) store result ∧
    match result with
    | .exited state => next state
    | .returned state => done_ state
    | .next _ => False

def Procedure.Exec (body : Procedure) (calls : Calls Fn) (procedures : ProcedureCalls)
    (backing : Backing) (prior : Locals) (done_ : Locals → Prop) : Prop :=
  let run := fun (stmt : S) (next : Locals → Prop) (store : Locals) =>
    stmt.eval calls procedures backing store next done_ (fun _ => False)
  let loopWith := whileExec calls procedures backing
  let fields := loopWith body.componentsTest body.components (run body.footer done_) done_
  let signatures := loopWith body.membersTest body.members (run body.middle fields) done_
  run body.entry signatures (body.locals.foldl (Declaration.eval calls) prior)

def Procedure.checked (body : Procedure) : Bool :=
  let variables := Declarations.scan [(.source,"text"), (.state,"outer"), (.metadata,"info")] ["outer","info"] body.locals
  let stmt := fun (s : S) (loop : Bool) =>
    s.wellFormed names loop && s.scoped variables.2.1 variables.2.2 && s.namedCorrect parameters
  let test := fun (e : E .truth) => e.logical && e.wellFormed names && e.scoped variables.2.1 && e.namedCorrect parameters
  variables.1 && body.locals.all (Declaration.wellFormed names) && body.locals.all (Declaration.namedCorrect parameters) &&
    stmt body.entry false && test body.membersTest && stmt body.members true && stmt body.middle false &&
    test body.componentsTest && stmt body.components true && stmt body.footer false

theorem procedure_checked : procedure.checked = true := by decide +kernel

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
