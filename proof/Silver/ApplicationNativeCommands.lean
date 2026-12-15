module

public import Silver.ApplicationNativeGuards
public import Silver.ApplicationNativeInitialization
import all Init.Data.Repr

@[expose] public section

/-! Typed assignments and bounded Ada loops for package frame helpers.
Loop bounds are evaluated once at entry, early returns propagate through every
enclosing command, and the loop parameter's outer binding is restored on exit.
Active-prefix table updates have the representation scope documented in the
expression core; the frame interpretation proves their index bounds. Loop
invariants are retained as typed annotations and have no state effect here;
their complete proof obligations remain part of the native checkpoint. -/
namespace Silver.ApplicationNative

inductive Place (Fn : Ty → Type) : Ty → Type
  | variable (name : String) : Place Fn ty
  | field : Field owner ty → Place Fn owner → Place Fn ty
  | index : Index owner index ty → Place Fn owner → Expr Fn index → Place Fn ty

variable {Fn : Ty → Type} {resultType : Ty}

def Place.expression : Place Fn ty → Expr Fn ty
  | .variable name => .variable name
  | .field projection owner => .field projection owner.expression
  | .index selection owner key => .index selection owner.expression key

def Place.set (calls : Calls Fn) (locals : Locals) : Place Fn ty → ty.meaning → Locals
  | .variable name, value => locals.set _ name value
  | .field projection owner, value =>
      owner.set calls locals (projection.set (owner.expression.eval calls locals) value)
  | .index selection owner key, value =>
      owner.set calls locals (selection.set (owner.expression.eval calls locals) (key.eval calls locals) value)

inductive Command (Fn : Ty → Type) (resultType : Ty)
  | nothing
  | assign : Place Fn ty → Expr Fn ty → Command Fn resultType
  | sequence : Command Fn resultType → Command Fn resultType → Command Fn resultType
  | choose : Expr Fn .truth → Command Fn resultType → Command Fn resultType → Command Fn resultType
  | invariant : Expr Fn .truth → Command Fn resultType
  | forRange (name : String) : Expr Fn .number → Expr Fn .number →
      Command Fn resultType → Command Fn resultType
  | returned : Expr Fn resultType → Command Fn resultType

/-- Execute consecutive inclusive range values with an ordinary early-return
continuation. A null range executes no body. -/
def forValues (body : Locals → (Locals → resultType.meaning) → resultType.meaning)
    (name : String) (values : List Nat) (locals : Locals)
    (next : Locals → resultType.meaning) : resultType.meaning :=
  match values with
  | [] => next locals
  | value :: rest => body (locals.set .number name value)
      (fun updated => forValues body name rest updated next)

def Command.eval (calls : Calls Fn) (locals : Locals) (next : Locals → resultType.meaning) :
    Command Fn resultType → resultType.meaning
  | .nothing => next locals
  | .assign place value => next (place.set calls locals (value.eval calls locals))
  | .sequence first rest => first.eval calls locals (fun updated => rest.eval calls updated next)
  | .choose test yes no => if test.eval calls locals then yes.eval calls locals next else no.eval calls locals next
  | .invariant _ => next locals
  | .forRange name first last body =>
      let low := first.eval calls locals
      let values := (List.range (last.eval calls locals + 1 - low)).map (low + ·)
      forValues (fun current continuation => body.eval calls current continuation) name values locals
        (fun updated => next (updated.set .number name (locals .number name)))
  | .returned value => value.eval calls locals

mutual
def Command.render (names : FunctionNames Fn) : Command Fn resultType → List String
  | .nothing => []
  | .assign place value => place.expression.render names ++ [":="] ++ value.render names ++ [";"]
  | .sequence first rest => first.render names ++ rest.render names
  | .choose test yes no => ["if"] ++ test.render names ++ ["then"] ++ yes.render names ++
      no.renderElse names ++ ["end", "if", ";"]
  | .invariant test => ["pragma", "loop_invariant", "("] ++ test.render names ++ [")", ";"]
  | .forRange name first last body => ["for", name, "in"] ++ first.render names ++ [".."] ++
      last.render names ++ ["loop"] ++ body.render names ++ ["end", "loop", ";"]
  | .returned value => ["return"] ++ value.render names ++ [";"]
def Command.renderElse (names : FunctionNames Fn) : Command Fn resultType → List String
  | .nothing => []
  | .choose test yes no => ["elsif"] ++ test.render names ++ ["then"] ++ yes.render names ++ no.renderElse names
  | command => ["else"] ++ command.render names
end

def Command.list (commands : List (Command Fn resultType)) : Command Fn resultType :=
  commands.foldr .sequence .nothing

structure Declaration (Fn : Ty → Type) where
  type : Ty
  name : String
  typeName : List String
  constant : Bool := false
  initial : Option (Expr Fn type)
  additionalNames : List String := []
  constraint : Option (Expr Fn .number) := none

def Declaration.names (declaration : Declaration Fn) : List String :=
  declaration.name :: declaration.additionalNames

def Declaration.render (names : FunctionNames Fn) (declaration : Declaration Fn) : List String :=
  [declaration.name] ++ declaration.additionalNames.flatMap (fun name => [",", name]) ++ [":"] ++
    (if declaration.constant then ["constant"] else []) ++ declaration.typeName ++
    (match declaration.constraint with
      | none => []
      | some count =>
        (if declaration.type = .source then ["(", "1", ".."] else ["("]) ++ count.render names ++ [")"]) ++
    (match declaration.initial with
      | none => []
      | some initial => [":="] ++ initial.render names) ++ [";"]

def Declaration.eval (calls : Calls Fn) (locals : Locals) (declaration : Declaration Fn) : Locals :=
  match declaration.initial with
  | some initial =>
      let value := initial.eval calls locals
      declaration.names.foldl (fun current name => current.set declaration.type name value) locals
  | none => declaration.names.foldl (fun current name =>
      current.set declaration.type name (Initialization.value declaration.type (locals declaration.type name))) locals

/-- On leaving a declarative region, restore every hidden binding, including a
same-named outer object of another type. Other writes remain observable. -/
def Declarations.restore (declarations : List (Declaration Fn)) (before after : Locals) : Locals :=
  fun ty name => if name ∈ declarations.flatMap Declaration.names then before ty name else after ty name

structure Body (Fn : Ty → Type) (resultType : Ty) where
  name : String
  declarations : List (Declaration Fn)
  commands : Command Fn resultType

def Body.render (names : FunctionNames Fn) (body : Body Fn resultType) : List String :=
  body.declarations.flatMap (Declaration.render names) ++ ["begin"] ++
    body.commands.render names ++ ["end", body.name, ";"]

def Body.eval (body : Body Fn resultType) (calls : Calls Fn) (locals : Locals) : resultType.meaning :=
  body.commands.eval calls (body.declarations.foldl (Declaration.eval calls) locals) (fun _ => resultType.default)

def Place.root : Place Fn ty → String
  | .variable name => name
  | .field _ owner | .index _ owner _ => owner.root

def Declaration.validType : Ty → List String → Bool
  | .number, spelling => decide (spelling ∈ [["natural"], ["literal_position"], ["subtype_count"],
      ["boolean_count"], ["scalar_expressions", ".", "binding_count"], ["array_bindings", ".", "binding_count"],
      ["packages", ".", "export_count_type"], ["packages", ".", "routine_count_type"],
      ["packages", ".", "formal_count_type"], ["packages", ".", "state_id"],
      ["packages", ".", "state_count_type"], ["packages", ".", "type_id"]])
  | .truth, spelling => spelling == ["boolean"]
  | .source, spelling => spelling == ["string"]
  | .contextClauses, spelling => spelling == ["names", ".", "context_result"]
  | .conditionResult, spelling => spelling == ["condition_result"]
  | .activeFlow, spelling => spelling == ["scalar_flow"]
  | .interval, spelling => spelling == ["scalars", ".", "interval"]
  | .mode, spelling => spelling == ["procedures", ".", "parameter_mode"]
  | .state, spelling => spelling == ["parser_state"]
  | .functionType, spelling => spelling == ["function_type_result"]
  | .scalarConstraint, spelling => spelling == ["scalar_constraint_result"]
  | .scalarResult, spelling => spelling == ["scalar_expressions", ".", "expression_result"]
  | .staticBooleanResult, spelling => spelling == ["static_boolean_result"]
  | .packageType, spelling => spelling == ["package_type_result"]
  | .objectResult, spelling => spelling == ["package_object_result"]
  | .routine, spelling => spelling == ["packages", ".", "routine"]
  | .formal, spelling => spelling == ["packages", ".", "formal"]
  | .exportItem, spelling => spelling == ["packages", ".", "export_declaration"]
  | .stateDeclaration, spelling => spelling == ["packages", ".", "state_declaration"]
  | .nameSpan, spelling => decide (spelling ∈ [["packages", ".", "name_span"], ["silver_package_bindings", ".", "name_span"]])
  | .stateSet, spelling => spelling == ["packages", ".", "state_set"]
  | .routineSet, spelling => spelling == ["packages", ".", "routine_set"]
  | .reference, spelling => spelling == ["scalar_expressions", ".", "name_reference"]
  | .functionFormal, spelling => spelling == ["functions", ".", "formal"]
  | .procedureFormal, spelling => spelling == ["procedures", ".", "formal"]
  | .subtypeBinding, spelling => spelling == ["subtype_binding"]
  | .scalarBinding, spelling => spelling == ["scalar_expressions", ".", "binding"]
  | .booleanBinding, spelling => spelling == ["boolean_binding"]
  | .packageActuals, spelling => spelling == ["package_actual_array"]
  | .packageSeen, spelling => spelling == ["package_seen_array"]
  | .appScan, spelling => spelling == ["application_scan"]
  | .appCall, spelling => spelling == ["application_call"]
  | .parseContext, spelling => spelling == ["body_context"]
  | _, _ => false

/-- State_Set has no native component defaults; its incoming fixed-array cells
remain arbitrary until the source explicitly assigns them. Other fixed arrays
without component defaults need an explicit initializer here. Constrained record
allocation is recorded separately by `Declaration.Allocated`; elaboration
preserves its already allocated scan shape. -/
def Declaration.implicitSupported : Ty → Bool
  | .number | .truth | .mode | .state | .functionType | .packageType | .objectResult
  | .routine | .formal | .exportItem | .stateDeclaration | .nameSpan | .reference
  | .functionFormal | .procedureFormal | .subtypeBinding | .scalarBinding | .booleanBinding
  | .conditionResult | .activeFlow | .interval | .appScan | .appCall | .scalarConstraint | .scalarResult | .staticBooleanResult | .stateSet | .routineSet => true
  | _ => false

def Declaration.needsConstraint : Ty → Bool
  | .conditionResult | .activeFlow | .appScan | .appCall | .source => true
  | _ => false

/-- The local storage of an implicitly initialized discriminated object has the
declared discriminant. This is an allocation obligation, not an initialized-value
assumption. Uninitialized components still range over every value of that shape. -/
def Declaration.Allocated (calls : Calls Fn) (locals : Locals) (declaration : Declaration Fn) : Prop :=
  match declaration.initial, declaration.constraint with
  | none, some count => ∀ name ∈ declaration.names,
      match declaration.type with
      | .conditionResult =>
        (locals .conditionResult name).whenTrue.count = count.eval calls locals ∧
        (locals .conditionResult name).whenFalse.count = count.eval calls locals
      | .activeFlow => (locals .activeFlow name).count = count.eval calls locals
      | .appScan => (locals .appScan name).count = count.eval calls locals
      | .appCall => (locals .appCall name).count = count.eval calls locals
      | _ => True
  | _, _ => True

def Declaration.wellFormed (names : FunctionNames Fn) (declaration : Declaration Fn) : Bool :=
  declaration.names.all identifier && decide declaration.names.Nodup &&
    Declaration.validType declaration.type declaration.typeName &&
    (if Declaration.needsConstraint declaration.type then
      declaration.constraint.isSome || declaration.initial.isSome
     else declaration.constraint.isNone) &&
    (match declaration.constraint with
      | none => true
      | some count =>
        (if declaration.type = .source then count.simple else count.expression) && count.wellFormed names) &&
    (match declaration.initial with
      | none => !declaration.constant && Declaration.implicitSupported declaration.type
      | some initial => initial.expression && initial.wellFormed names)

def Declaration.scan (scope : Scope) (writable : List String) (declaration : Declaration Fn) :
    Bool × Scope × List String :=
  let valid := declaration.initial.all (fun initial => initial.scoped scope) &&
    declaration.constraint.all (fun count => count.scoped scope)
  let scope := declaration.names.foldl (fun current name => current.bind declaration.type name) scope
  let writable := writable.filter (fun name => name ∉ declaration.names)
  (valid, scope, if declaration.constant then writable else declaration.names ++ writable)

def Declarations.scan (scope : Scope) (writable : List String) (declarations : List (Declaration Fn)) :
    Bool × Scope × List String :=
  declarations.foldl (fun result declaration =>
    let next := declaration.scan result.2.1 result.2.2
    (result.1 && next.1, next.2)) (true, scope, writable)

def Command.wellFormed (names : FunctionNames Fn) : Command Fn resultType → Bool
  | .nothing => true
  | .assign place value => place.expression.wellFormed names && value.expression && value.wellFormed names
  | .sequence first rest => first.wellFormed names && rest.wellFormed names
  | .choose test yes no => test.logical && test.wellFormed names && yes.wellFormed names && no.wellFormed names
  | .invariant test => (test.logical || test.conditional || test.quantified) && test.wellFormed names
  | .forRange name first last body => identifier name && first.simple && last.simple &&
      first.wellFormed names && last.wellFormed names && body.wellFormed names
  | .returned value => value.expression && value.wellFormed names

def Command.scoped (scope : Scope) (writable : List String) : Command Fn resultType → Bool
  | .nothing => true
  | .assign place value => decide (place.root ∈ writable) &&
      place.expression.scoped scope && value.scoped scope
  | .sequence first rest => first.scoped scope writable && rest.scoped scope writable
  | .choose test yes no => test.scoped scope && yes.scoped scope writable && no.scoped scope writable
  | .invariant test => test.scoped scope
  | .forRange name first last body => first.scoped scope && last.scoped scope &&
      body.scoped (scope.bind .number name) (writable.filter (· != name))
  | .returned value => value.scoped scope

def Body.wellFormed (names : FunctionNames Fn) (body : Body Fn resultType) : Bool :=
  identifier body.name && decide (body.declarations.flatMap Declaration.names).Nodup &&
    body.declarations.all (Declaration.wellFormed names) && body.commands.wellFormed names

def Body.scoped (scope : Scope) (body : Body Fn resultType) : Bool :=
  let scanned := Declarations.scan scope [] body.declarations
  scanned.1 && body.commands.scoped scanned.2.1 scanned.2.2

def Declaration.namedCorrect (parameters : FunctionParameters Fn) (declaration : Declaration Fn) : Bool :=
  declaration.initial.all (fun initial => initial.namedCorrect parameters) &&
    declaration.constraint.all (fun count => count.namedCorrect parameters)

def Command.namedCorrect (parameters : FunctionParameters Fn) : Command Fn resultType → Bool
  | .nothing => true
  | .assign place value => place.expression.namedCorrect parameters && value.namedCorrect parameters
  | .sequence first rest => first.namedCorrect parameters && rest.namedCorrect parameters
  | .choose test yes no => test.namedCorrect parameters && yes.namedCorrect parameters && no.namedCorrect parameters
  | .invariant test => test.namedCorrect parameters
  | .forRange _ first last body => first.namedCorrect parameters && last.namedCorrect parameters && body.namedCorrect parameters
  | .returned value => value.namedCorrect parameters

def Body.namedCorrect (parameters : FunctionParameters Fn) (body : Body Fn resultType) : Bool :=
  body.declarations.all (Declaration.namedCorrect parameters) && body.commands.namedCorrect parameters

namespace StructuralControls

theorem one_based_string_declaration :
    let result : Declaration NoFunctions :=
      ⟨.source, "result", ["string"], true, some candidateSlice, [], some (.variable "result_length")⟩
    result.render noNames = ["result", ":", "constant", "string", "(", "1", "..", "result_length", ")", ":=",
      "text", "(", "candidate", ".", "first", "..", "candidate", ".", "after", "-", "1", ")", ";"] ∧
    result.wellFormed noNames = true ∧
    {result with constraint := none}.wellFormed noNames = true ∧
    {result with constant := false, initial := none}.wellFormed noNames = false ∧
    {result with constraint := some (.ite atom (.number 1) (.number 2))}.wellFormed noNames = false ∧
    (result.scan [(.source, "text"), (.nameSpan, "candidate")] []).1 = false ∧
    (result.scan [(.source, "text"), (.nameSpan, "candidate"), (.number, "result_length")] []).1 = true ∧
    Declaration.validType .number ["natural"] = true ∧
    Declaration.validType .nameSpan ["silver_package_bindings", ".", "name_span"] = true := by
  decide +kernel

/-- The constrained object is rebased at one. Native range and length checks
establish that its initializer fits; evaluation copies the selected bytes. -/
theorem one_based_string_value (calls : Calls Fn) (locals : Locals)
    (name : String) (count : Expr Fn .number) (initial : Expr Fn .source) :
    Declaration.eval calls locals ⟨.source, name, ["string"], true, some initial, [], some count⟩ =
      locals.set .source name (initial.eval calls locals) := rfl

end StructuralControls

end Silver.ApplicationNative
