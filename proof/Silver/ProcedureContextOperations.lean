module

public import Silver.PredicateParseContext
public import Silver.PackageBindings
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.Predicate
open Compose

namespace OperationLookup
open PackageBindings SourceBridge

inductive LocalTest | contextMask | operandMask | stringName | scalarName | arrayName | arrayType | booleanName

def LocalTest.eval (test : LocalTest) (text : Source) (ctx : ParseContext) (name mask : NameSpan) : Bool :=
  match test with
  | .contextMask => sameName ⟨1, text⟩ name ⟨ctx.maskFirst, ctx.maskAfter⟩
  | .operandMask => sameName ⟨1, text⟩ name mask
  | .stringName => decide (lookupName text ctx.names name.first name.after ≠ 0)
  | .scalarName => decide (ScalarExpression.lookup text ctx.scalarNames name.first name.after ≠ 0)
  | .arrayName => decide (ArrayBindings.lookup text ctx.arrayNames name.first name.after ≠ 0)
  | .arrayType => decide (ArrayBindings.lookupType text ctx.arrayTypes name.first name.after ≠ 0)
  | .booleanName => decide (BooleanBindings.lookup text ctx.booleanNames name.first name.after ≠ 0)

def LocalTest.render : LocalTest → List String
  | .contextMask => expectedTokens "Packages.Same_Name (Text, (First, After), (Context.Mask_First, Context.Mask_After))"
  | .operandMask => expectedTokens "Packages.Same_Name (Text, (First, After), Mask)"
  | .stringName => expectedTokens "Lookup_Name (Text, Context.Names, First, After) /= 0"
  | .scalarName => expectedTokens "Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After) /= 0"
  | .arrayName => expectedTokens "Array_Bindings.Lookup (Text, Context.Array_Names, First, After) /= 0"
  | .arrayType => expectedTokens "Array_Bindings.Lookup_Type (Text, Context.Array_Names.Types, First, After) /= 0"
  | .booleanName => expectedTokens "Lookup_Boolean (Text, Context.Boolean_Names, First, After) /= 0"

def localTests : List LocalTest := [.contextMask, .operandMask, .stringName, .scalarName, .arrayName, .arrayType, .booleanName]

def localHides (context : ParseContext) (text : Source) (position : Nat) (mask : NameSpan) : Bool :=
  let first := skipAt text position
  let name : NameSpan := ⟨first, nameAfter text first⟩
  localTests.any fun test => test.eval text context name mask

/-- Both native lookup arguments use the same Local_Hides value. The outer
operation and the outer package prefix have separate hiding rules. -/
def eval (context : ParseContext) (text : Source) (position : Nat)
    (op : Names.Operation) (mask : NameSpan) : Nat :=
  let hidden := localHides context text position mask
  Names.operationAfter text position op (hidden || context.subtypeHiding.get op)
    context.contextFirst context.packageFirst context.packageAfter
    (hidden || if op = .output ∨ op = .partialOutput then context.ioHidden else context.argumentsHidden)

def rendered : List String :=
  expectedTokens "declare First : constant Literal_Position := Skip_At (Text, Position);" ++
  expectedTokens "After : constant Literal_Position := Name_After (Text, First);" ++
  expectedTokens "Local_Hides : constant Boolean :=" ++ List.intercalate ["or", "else"] (localTests.map LocalTest.render) ++
  expectedTokens "; begin Names.Operation_After (Text, Position, Operation, Local_Hides or Context.Subtype_Hiding (Operation)," ++
  expectedTokens "Context.Context_First, Context.Package_First, Context.Package_After," ++
  expectedTokens "Local_Hides or (if Operation in Names.Output_Call | Names.Partial_Output_Call then Context.IO_Hidden else Context.Arguments_Hidden))"

def signature : List String := expectedTokens
  "(Text : String; Context : Body_Context; Position : Literal_Position; Operation : Names.Operation_Kind; Mask : Packages.Name_Span := Packages.No_Name) return Literal_Position"

def contract : List String := expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Position <= Text'Last + 1, Post => Call_After'Result = 0 or else Call_After'Result in Position + 1 .. Text'Last + 1"

def Checked (tokens : List String) : Prop :=
  functionHeader "call_after" ";" tokens = some (signature ++ contract) ∧
  functionHeader "call_after" "is" tokens = some signature ∧
  expressionDeclaration "call_after" tokens = some (rendered, [])

end OperationLookup

def ParseContext.callAfter (context : ParseContext) (text : Source) (position : Nat)
    (op : Names.Operation) (mask : PackageBindings.NameSpan := {}) : Nat :=
  OperationLookup.eval context text position op mask

theorem ParseContext.callAfter_range (context : ParseContext) (text : Source) (position : Nat)
    (op : Names.Operation) (mask : PackageBindings.NameSpan) (bound : position ≤ text.length + 1) :
    context.callAfter text position op mask = 0 ∨
      (position < context.callAfter text position op mask ∧ context.callAfter text position op mask ≤ text.length + 1) :=
  Names.operationAfter_range text position op _ _ _ _ bound _

/-- Compare the full lookup with the separate-environment Compose helper on
every input. A qualified head depends on prefix visibility. A bare operation
may additionally be hidden by either of the two independent masks. -/
theorem ParseContext.callAfter_projected (ctx : ParseContext) (text : Source) (position : Nat)
    (op : Names.Operation) (mask : PackageBindings.NameSpan) :
    let first := skipAt text position
    let name : PackageBindings.NameSpan := ⟨first, nameAfter text first⟩
    let masked := OperationLookup.LocalTest.contextMask.eval text ctx name mask ||
      OperationLookup.LocalTest.operandMask.eval text ctx name mask
    let prefixHidden := OperationLookup.localHides ctx text position mask ||
      (if op = .output ∨ op = .partialOutput then ctx.ioHidden else ctx.argumentsHidden)
    let qualified := Names.take text (Names.take text position
      (if op = .output ∨ op = .partialOutput then "silver_io" else "silver_arguments") true) "." false
    let projected := Compose.callAfter text ctx.names position op ctx.scalarNames ctx.arrayTable
      (ctx.subtypeHiding.get op) ctx.booleanNames ctx.contextFirst ctx.packageFirst ctx.packageAfter
    ctx.callAfter text position op mask =
      if qualified ≠ 0 then (if prefixHidden then 0 else projected) else (if masked then 0 else projected) := by
  let first := skipAt text position
  let after := nameAfter text first
  let name : PackageBindings.NameSpan := ⟨first, after⟩
  let masked := OperationLookup.LocalTest.contextMask.eval text ctx name mask ||
    OperationLookup.LocalTest.operandMask.eval text ctx name mask
  let occupied := decide (lookupName text ctx.names first after ≠ 0 ∨
    ScalarExpression.lookup text ctx.scalarNames first after ≠ 0 ∨
    ArrayBindings.lookup text ctx.arrayNames first after ≠ 0 ∨ ArrayBindings.lookupType text ctx.arrayTypes first after ≠ 0 ∨
    BooleanBindings.lookup text ctx.booleanNames first after ≠ 0)
  let hidden := OperationLookup.localHides ctx text position mask
  have hide : hidden = (masked || occupied) := by
    simp [hidden, masked, occupied, OperationLookup.localHides, OperationLookup.localTests,
      OperationLookup.LocalTest.eval, name, first, after, Bool.decide_or, Bool.or_assoc]
  let hiddenPrefix := hidden || (if op = .output ∨ op = .partialOutput then ctx.ioHidden else ctx.argumentsHidden)
  let qualified := Names.take text (Names.take text position
    (if op = .output ∨ op = .partialOutput then "silver_io" else "silver_arguments") true) "." false
  let select := fun short packagePrefix => Names.operationAfter text position op short
    ctx.contextFirst ctx.packageFirst ctx.packageAfter packagePrefix
  let reduced := select (occupied || ctx.subtypeHiding.get op) false
  change select (hidden || ctx.subtypeHiding.get op) hiddenPrefix =
    if qualified ≠ 0 then (if hiddenPrefix then 0 else reduced) else (if masked then 0 else reduced)
  rw [hide]
  by_cases bare : qualified = 0 <;> cases m : masked <;> cases pref : hiddenPrefix <;>
    simp only [select, reduced, Names.operationAfter, qualified] at bare ⊢ <;>
    simp [bare]

end Silver.Predicate
