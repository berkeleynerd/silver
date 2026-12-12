module

public import Silver.ProtectedControlMaskTrace
public import Silver.ProtectedLockGraph

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Locking
open PackageBindings ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed

/-- The scalar operand retains every root call, including a whole protected
getter. A library identity is a one-based slot in the native routine table. -/
def ExpressionEdges (info : Metadata) (caller : Caller) (e : ReadExpression) : Prop :=
  ∀ key ∈ e.term.calls, ∀ id, key.callee = .packageFunction id →
    0 < id → id ≤ maxRoutines → Direct info caller id

/-- A whole scalar assignment is the only basic leaf admitting a getter. -/
def BasicEdges (info : Metadata) (caller : Caller) : Statements.Statement → Prop
  | .assignment _ rhs => ExpressionEdges info caller rhs.expression
  | _ => True

/-- Include the ordinary wrappers as well as the acquiring procedures. -/
def ProcedureEdges (info : Metadata) (caller : Caller) : ProcedureCall.Statement → Prop
  | .libraryCall id _ _ => Direct info caller id
  | .localCall _ _ => True

/-- Syntactic coverage of every possible acquisition site and wrapper
call. Both arms and the complete loop body are included independently of
the invocation's input, branch choices and iteration count. -/
def BlockEdges (info : Metadata) (caller : Caller) : ControlBlocks.Block → Prop
  | .empty => True
  | .basic item rest => BasicEdges info caller item ∧ BlockEdges info caller rest
  | .procedure call rest => ProcedureEdges info caller call ∧ BlockEdges info caller rest
  | .conditional _ yes no rest =>
    BlockEdges info caller yes ∧ BlockEdges info caller no ∧ BlockEdges info caller rest
  | .iteration _ _ _ body rest => BlockEdges info caller body ∧ BlockEdges info caller rest

end Silver.Packages.ProtectedObjects.Locking
