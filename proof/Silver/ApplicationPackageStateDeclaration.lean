module

public import Silver.ApplicationNativeCore
public import Silver.ApplicationPackageBodiesUnit
public import Silver.SourceDeclarations
import all Init.Data.Repr

@[expose] public section

namespace Silver.ApplicationPackageBodies.StateDeclarationSource
open ApplicationNative ApplicationPackageDeclarations SourceBridge

/-- The nine fields are shared by protected components and ordinary package
globals. In particular the declared subtype and interval are distinct from
the value and span of the initializer. -/
def fields {Fn : Ty → Type} (object : Expr Fn .objectResult) : Expr Fn .stateDeclaration :=
  .stateDeclarationValue (.field .objectName object) (.field .markKind (.field .objectMark object))
    (.field .markName (.field .objectMark object)) (.field .markIdentity (.field .objectMark object))
    (.field .markBounds (.field .objectMark object)) (.field .objectInitialBounds object)
    (.field .objectInitFirst object) (.field .objectInitAfter object) (.field .objectBooleanValue object)

theorem fields_meaning {Fn : Ty → Type} (object : Expr Fn .objectResult) (functions : Calls Fn) (locals : Locals) :
    (fields object).eval functions locals = stateDeclaration (object.eval functions locals) := rfl

def body : Expr (fun _ => Empty) .stateDeclaration := fields (.variable "object")

def bodyTokens : List String := body.render (fun symbol => nomatch symbol)

theorem body_meaning (locals : Locals) :
    body.eval (fun _ symbol => nomatch symbol) locals = stateDeclaration (locals .objectResult "object") := rfl

structure Checked (tokens : List String) : Prop where
  header : functionHeader "state_declaration" "is" tokens =
    some (expectedTokens "(Object : Package_Object_Result) return Packages.State_Declaration")
  aggregate : (expressionDeclaration "state_declaration" tokens).map
    (fun (inner, aspects) => (["("] ++ inner ++ [")"], aspects)) =
    some (bodyTokens, expectedTokens "with Global => null")

def fragment : List String := [
  "function", "state_declaration", "(", "object", ":", "package_object_result", ")", "return", "packages", ".", "state_declaration", "is", "(", "name",
  "=>", "object", ".", "name", ",", "kind", "=>", "object", ".", "mark", ".", "kind", ",", "type_name",
  "=>", "object", ".", "mark", ".", "name", ",", "type_identity", "=>", "object", ".", "mark", ".", "identity",
  ",", "declared_bounds", "=>", "object", ".", "mark", ".", "bounds", ",", "initial_bounds", "=>", "object", ".", "initial_bounds",
  ",", "initializer_first", "=>", "object", ".", "init_first", ",", "initializer_after", "=>", "object", ".", "init_after", ",", "boolean_initial",
  "=>", "object", ".", "boolean_value", ")", "with", "global", "=>", "null", ";"]

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem fragment_checked : Checked fragment where
  header := by decide +kernel
  aggregate := by decide +kernel

end Silver.ApplicationPackageBodies.StateDeclarationSource
