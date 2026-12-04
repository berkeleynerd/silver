module

public import Silver.PredicateConditionAdmission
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

end Silver.Predicate
