module

public import Silver.ApplicationPackageProcedureControl
public import Silver.ApplicationPackageStateDeclaration
public import Silver.ProtectedBodyCompletions

@[expose] public section

/-! Typed Package_Body_At source, including both original while loops, partial
metadata writes, exact state-table growth and the complete end-of-unit test. -/
namespace Silver.ApplicationPackageUnit.Native
open ApplicationNative
open ApplicationPackageProcedure

inductive Fn : Ty → Type
  | readContext : Fn (.arrow .source (.arrow .number .contextClauses))
  | validState : Fn (.arrow .source (.arrow .state .truth))
  | packageWord : Fn (.arrow .source (.arrow .number (.arrow .spelling .number)))
  | skipAt : Fn (.arrow .source (.arrow .number .number))
  | nameAfter : Fn (.arrow .source (.arrow .number .number))
  | takeToken : Fn (.arrow .source (.arrow .number (.arrow .token .number)))
  | sparkPragmaAfter : Fn (.arrow .source (.arrow .number .number))
  | sameName : Fn (.arrow .source (.arrow .nameSpan (.arrow .nameSpan .truth)))
  | maxStates : Fn .number
  | noName : Fn .nameSpan
  | stateDeclaration : Fn (.arrow .objectResult .stateDeclaration)
  | objectAt : Fn (.arrow .source (.arrow .state (.arrow .metadata .objectResult)))

def functionNames : FunctionNames Fn
  | _, .readContext => ["names", ".", "read_context"]
  | _, .validState => ["valid_state"]
  | _, .packageWord => ["package_word"]
  | _, .skipAt => ["skip_at"]
  | _, .nameAfter => ["name_after"]
  | _, .takeToken => ["take_token"]
  | _, .sparkPragmaAfter => ["spark_pragma_after"]
  | _, .sameName => ["packages", ".", "same_name"]
  | _, .maxStates => ["packages", ".", "max_states"]
  | _, .noName => ["packages", ".", "no_name"]
  | _, .stateDeclaration => ["state_declaration"]
  | _, .objectAt => ["package_object_at"]

def modelFunctions (calls : ApplicationPackageBodies.UnitCalls) : Calls Fn
  | _, .readContext => calls.readContext
  | _, .validState => calls.validState
  | _, .packageWord => calls.packageWord
  | _, .skipAt => calls.skipAt
  | _, .nameAfter => calls.nameAfter
  | _, .takeToken => calls.takeToken
  | _, .sparkPragmaAfter => calls.sparkPragmaAfter
  | _, .sameName => calls.sameName
  | _, .maxStates => PackageBindings.maxStates
  | _, .noName => {}
  | _, .stateDeclaration => ApplicationPackageBodies.stateDeclaration
  | _, .objectAt => fun text frame info => calls.objectAt text frame info false

def modelProcedures (calls : ApplicationPackageBodies.UnitCalls) : ProcedureCalls where
  signature := fun _ _ info _ => ⟨info, Compose.invalidState⟩
  appendFormal := fun _ _ _ _ => Compose.invalidState
  completion := calls.completionAt
  protectedBody := Packages.ProtectedObjects.BodyFrame.readBodyWith calls.completionAt

abbrev text : Expr Fn .source := .variable "text"
abbrev info : Expr Fn .metadata := .variable "info"
abbrev globals : Expr Fn .state := .variable "globals"
abbrev object : Expr Fn .objectResult := .variable "object"
abbrev position : Expr Fn .number := .field .statePosition globals
abbrev token (first : Expr Fn .number) (kind : Compose.ShellToken) : Expr Fn .number :=
  .app (.app (.app (.function .takeToken) text) first) (.token kind)
abbrev skip (first : Expr Fn .number) : Expr Fn .number := .app (.app (.function .skipAt) text) first
abbrev after (first : Expr Fn .number) : Expr Fn .number := .app (.app (.function .nameAfter) text) first
abbrev word (first : Expr Fn .number) (value : String) : Expr Fn .number :=
  .app (.app (.app (.function .packageWord) text) first) (.word value)
abbrev same (first last : Expr Fn .number) : Expr Fn .truth :=
  .app (.app (.app (.function .sameName) text) (.nameSpan first last))
    (.nameSpan (.field .infoNameFirst info) (.field .infoNameAfter info))

abbrev bodyFirst : Expr Fn .number := .field .unitFirst (.index .unit info (.unitKind .packageBody))
abbrev clauses : Expr Fn .contextClauses := .variable "clauses"

def declarations : List (Declaration Fn) := [
  {
    type := .contextClauses
    name := "clauses"
    typeName := ["names", ".", "context_result"]
    constant := true
    initial := some (.app (.app (.function .readContext) text) bodyFirst)},
  {
    type := .number
    name := "first"
    typeName := ["literal_position"]
    constant := true
    initial := some (skip (word (word (.field .contextAfter clauses) "package") "body"))},
  {
    type := .number
    name := "last"
    typeName := ["literal_position"]
    constant := true
    initial := some (after (.variable "first"))},
  {type := .state, name := "globals", typeName := ["parser_state"],
    initial := some (.update (.variable "exports") (.one .stateContextFirst bodyFirst))},
  {type := .objectResult, name := "object", typeName := ["package_object_result"], initial := none},
  {
    type := .number
    name := "end_first"
    additionalNames := ["end_last", "following", "before"]
    typeName := ["literal_position"]
    initial := none}]

def objectLoopTest : Expr Fn .truth :=
  .andThen (.andThen (.eq (token position (.word "function")) (.number 0))
    (.eq (token position (.word "procedure")) (.number 0)))
    (.eq (token position (.word "end")) (.number 0))

def declarationValue : Expr Fn .stateDeclaration :=
  .app (.function .stateDeclaration) object

def objectLoopBody : ApplicationPackageProcedure.Command Fn := .list [
  .invariant (.andThen (.app (.app (.function .validState) text) globals) (.gt position (.number 0))),
  .increases position,
  .choose (.eq (.field .stateCount info) (.function .maxStates)) .returned .nothing,
  .assign (.variable "before") position,
  .assign (.variable "object") (.app (.app (.app (.function .objectAt) text) globals) info),
  .choose (.orElse (.le (.field .statePosition (.field .objectFrame object)) (.variable "before"))
    (.field .objectConstantObject object)) .returned .nothing,
  .primitive (.growState (.variable "info") declarationValue),
  .assign (.variable "globals") (.field .objectFrame object)]

def routineLoopBody : ApplicationPackageProcedure.Command Fn := .list [
  .invariant (.andThen (.app (.app (.function .validState) text) globals) (.gt position (.number 0))),
  .increases (.field .infoCompleted info),
  .assign (.variable "before") position,
  .primitive (.completion text (.variable "globals") (.variable "info")),
  .choose (.le position (.variable "before")) .returned .nothing]

def prefixCommands : ApplicationPackageProcedure.Command Fn := .list [
  .assign (.variable "accepted") (.truth false),
  .choose (.not (same (.variable "first") (.variable "last"))) .returned .nothing,
  .assign (.field .infoIOLoaded (.variable "info"))
    (.eagerOr (.field .contextIOWith clauses) (.field .contextArgumentsWith clauses)),
  .assign (.field .infoBodyNameFirst (.variable "info")) (.variable "first"),
  .assign (.field .infoBodyNameAfter (.variable "info")) (.variable "last"),
  .assign (.field .statePosition (.variable "globals"))
    (.app (.app (.function .sparkPragmaAfter) text) (token (.variable "last") (.word "is"))),
  .choose (.eq position (.number 0)) .returned .nothing]

def protectedCommands : ApplicationPackageProcedure.Command Fn :=
  .choose (.nameNe (.field .protectedObject info) (.function .noName))
    (.list [
      .primitive (.protectedBody text (.variable "globals") (.variable "info")),
      .choose (.eq position (.number 0)) .returned .nothing])
    .nothing

def footerCommands : ApplicationPackageProcedure.Command Fn := .list [
  .assign (.variable "end_first") (skip (token position (.word "end"))),
  .assign (.variable "end_last") (after (.variable "end_first")),
  .assign (.variable "following") (token (.variable "end_last") (.symbol ";")),
  .assign (.variable "accepted") (.andThen
    (.andThen (same (.variable "end_first") (.variable "end_last")) (.ne (.variable "following") (.number 0)))
    (.eq (skip (.variable "following")) (.add (.sourceLast text) (.number 1))))]

def commands : ApplicationPackageProcedure.Command Fn :=
  .sequence prefixCommands (.sequence
    (.whileLoop objectLoopTest objectLoopBody) (.sequence
      (.whileLoop (.lt (.field .infoCompleted info) (.field .routineCount info)) routineLoopBody)
      footerCommands))

def body : ApplicationPackageProcedure.Body Fn :=
  {name := "package_body_at", declarations, commands}

/-- The original object and ordinary completion loops follow the guarded
protected body. They consume the mutable frame and metadata it returns. -/
def currentCommands : ApplicationPackageProcedure.Command Fn :=
  .sequence prefixCommands (.sequence protectedCommands (.sequence
    (.whileLoop objectLoopTest objectLoopBody) (.sequence
      (.whileLoop (.lt (.field .infoCompleted info) (.field .routineCount info)) routineLoopBody)
      footerCommands)))

def currentBody : ApplicationPackageProcedure.Body Fn :=
  {body with commands := currentCommands}

abbrev CheckedTree : Prop := body.wellFormed functionNames = true ∧
  body.scoped [(.source, "text"), (.state, "exports"), (.metadata, "info"), (.truth, "accepted")]
    ["info", "accepted"] = true ∧
  body.namedCorrect (fun _ => []) = true

theorem checked_tree : CheckedTree := by decide +kernel

theorem current_tree : currentBody.wellFormed functionNames = true ∧
    currentBody.scoped [(.source, "text"), (.state, "exports"), (.metadata, "info"), (.truth, "accepted")]
      ["info", "accepted"] = true ∧ currentBody.namedCorrect (fun _ => []) = true := by decide +kernel

end Silver.ApplicationPackageUnit.Native
