module

public import Silver.ScalarOutputIntegerPhases
public import Silver.SourceDeclarations

@[expose] public section

/-! Typed cursor, test and result expressions for the relocated precedence
readers. Each call forwards the same native frame, including the catalogue
and watch. Its interpretation ranges over arbitrary implementations at that
frame and retains all five fields of each returned value. -/
namespace Silver.ScalarExpression.Native.OutputReader
open Precedence SourceBridge

inductive Reader | atom | group | primary | factor | term
  deriving DecidableEq

def Reader.name : Reader → String
  | .atom => "read_atom" | .group => "read_group" | .primary => "read_primary"
  | .factor => "read_factor" | .term => "read_term"

inductive CursorName | position | first | after | openAfter | operator
  deriving DecidableEq

def CursorName.name : CursorName → String
  | .position => "position" | .first => "first" | .after => "after"
  | .openAfter => "open_after" | .operator => "operator"

inductive ResultName | value | head | next
  deriving DecidableEq

def ResultName.name : ResultName → String
  | .value => "value" | .head => "head" | .next => "next"

inductive LevelTerm | input | constant (level : Level)
  deriving DecidableEq

def LevelTerm.render : LevelTerm → List String
  | .input => ["level"] | .constant .adding => ["adding"] | .constant .multiplying => ["multiplying"]

def LevelTerm.eval (level : Level) : LevelTerm → Level
  | .input => level | .constant fixed => fixed

structure Locals where
  cursor : CursorName → Nat
  result : ResultName → FullResult
  level : Level
  allowSign : Bool

def Locals.atCursor (l : Locals) (name : CursorName) (v : Nat) : Locals :=
  {l with cursor := fun n => if n = name then v else l.cursor n}

def Locals.atResult (l : Locals) (name : ResultName) (v : FullResult) : Locals :=
  {l with result := fun n => if n = name then v else l.result n}

structure PrimitiveCalls where
  takeOpening : Source → Nat → Nat
  skipAt : Source → Nat → Nat
  nameAfter : Source → Nat → Nat
  nameIs : Source → Nat → Nat → String → Bool
  binaryAfter : Source → Nat → Level → Nat
  lowercase : Nat → Nat
  unary : FullResult → Nat → FullResult
  binary : FullResult → FullResult → Nat → FullResult

/-- The same argument tuple is passed to every application. The frame
parameter can represent arbitrary native name tables, masks, initializer
cells, flow, caller context, catalogue and watched object. -/
structure ReaderCalls (Frame : Type) where
  read : Frame → Source → Reader → Nat → FullResult
  signed : Frame → Source → Nat → Bool → FullResult
  tail : Frame → Source → FullResult → Level → FullResult
  fold : Frame → Source → FullResult → Level → FullResult
  tailModel : Frame → Source → FullResult → Level → FullResult

inductive CursorTerm
  | localVar (name : CursorName)
  | resultAfter (name : ResultName)
  | openAt (p : CursorTerm)
  | skipAt (p : CursorTerm)
  | nameAfter (p : CursorTerm)
  | binaryAfter (p : CursorTerm) (level : LevelTerm)

def CursorTerm.render : CursorTerm → List String
  | .localVar n => [n.name]
  | .resultAfter n => [n.name, ".", "after"]
  | .openAt p => ["take_token", "(", "text", ","] ++ p.render ++ [",", "left_parenthesis", ")"]
  | .skipAt p => ["skip_at", "(", "text", ","] ++ p.render ++ [")"]
  | .nameAfter p => ["name_after", "(", "text", ","] ++ p.render ++ [")"]
  | .binaryAfter p level => ["binary_after", "(", "text", ","] ++ p.render ++ [","] ++ level.render ++ [")"]

def CursorTerm.eval (c : PrimitiveCalls) (text : Source) (l : Locals) : CursorTerm → Nat
  | .localVar n => l.cursor n
  | .resultAfter n => (l.result n).after
  | .openAt p => c.takeOpening text (p.eval c text l)
  | .skipAt p => c.skipAt text (p.eval c text l)
  | .nameAfter p => c.nameAfter text (p.eval c text l)
  | .binaryAfter p level => c.binaryAfter text (p.eval c text l) (level.eval l.level)

inductive Test
  | zero (p : CursorTerm) | nonzero (p : CursorTerm)
  | later (left right : CursorTerm) | atMost (left right : CursorTerm)
  | word (first after : CursorTerm) (name : String)
  | levelIs (want : Level)
  | andThen (left right : Test)

def Test.render : Test → List String
  | .zero p => p.render ++ ["=", "0"]
  | .nonzero p => p.render ++ ["/=", "0"]
  | .later left right => left.render ++ [">"] ++ right.render
  | .atMost left right => left.render ++ ["<="] ++ right.render
  | .word first after spelling => ["name_is", "(", "text", ","] ++ first.render ++ [","] ++ after.render ++
      [",", "\"" ++ spelling ++ "\"", ")"]
  | .levelIs want => ["level", "="] ++ (LevelTerm.constant want).render
  | .andThen left right => left.render ++ ["and", "then"] ++ right.render

def Test.eval (c : PrimitiveCalls) (text : Source) (l : Locals) : Test → Bool
  | .zero p => decide (p.eval c text l = 0)
  | .nonzero p => decide (p.eval c text l ≠ 0)
  | .later left right => decide (left.eval c text l > right.eval c text l)
  | .atMost left right => decide (left.eval c text l ≤ right.eval c text l)
  | .word first after spelling => c.nameIs text (first.eval c text l) (after.eval c text l) spelling
  | .levelIs want => decide (l.level = want)
  | .andThen left right => left.eval c text l && right.eval c text l

def passedNames : List String := [",", "names", ",", "mask_first", ",", "mask_after"]

def passedFrame (named : Bool := true) : List String :=
  [",", "arrays", ",", "initials", ",", "elaborating", ",", "array_reads", ",", "facts", ",", "declaration_count"] ++
  (if named then [",", "exec_context", "=>", "exec_context", ",", "catalog", "=>", "catalog", ",", "watch", "=>", "watch"]
   else [",", "exec_context", ",", "catalog", ",", "watch"])

inductive ValueExpr
  | invalid
  | localVar (name : ResultName)
  | read (reader : Reader) (p : CursorTerm)
  | signed (p : CursorTerm)
  | tail (v : ResultName) (level : LevelTerm)
  | fold (v : ResultName) (level : LevelTerm)
  | tailModel (v : ResultName) (level : LevelTerm)
  | absolute (v : ValueExpr)
  | binary (left right : ValueExpr) (operator : CursorTerm)
  | choose (test : Test) (yes no : ValueExpr)
  | elseIf (test : Test) (yes no : ValueExpr)
  | group (v : ValueExpr)

def tailArguments (name : String) (v : ResultName) (level : LevelTerm) (named : Bool := true) : List String :=
  [name, "(", "text", ",", v.name, ","] ++ level.render ++ passedNames ++ passedFrame named ++ [")"]

def ValueExpr.elseTokens : ValueExpr → List String
  | .elseIf .. => [] | _ => ["else"]

def ValueExpr.render : ValueExpr → List String
  | .invalid => ["scalar_expressions", ".", "invalid"]
  | .localVar n => [n.name]
  | .read reader p => [reader.name, "(", "text", ","] ++ p.render ++ passedNames ++ passedFrame ++ [")"]
  | .signed p => ["read_signed_term", "(", "text", ","] ++ p.render ++ passedNames ++ [",", "allow_sign"] ++ passedFrame ++ [")"]
  | .tail v level => tailArguments "read_tail" v level
  | .fold v level => tailArguments "fold_step" v level false
  | .tailModel v level => tailArguments "tail_model" v level
  | .absolute v => ["scalar_expressions", ".", "unary_result", "("] ++ v.render ++ [",", "'a'", ")"]
  | .binary left right op => ["scalar_expressions", ".", "binary_result", "("] ++ left.render ++ [","] ++ right.render ++
      [",", "lowercase", "(", "text", "("] ++ op.render ++ [")", ")", ")"]
  | .choose test yes no => ["if"] ++ test.render ++ ["then"] ++ yes.render ++ no.elseTokens ++ no.render
  | .elseIf test yes no => ["elsif"] ++ test.render ++ ["then"] ++ yes.render ++ no.elseTokens ++ no.render
  | .group v => ["("] ++ v.render ++ [")"]

def ValueExpr.eval (c : PrimitiveCalls) (calls : ReaderCalls frame) (f : frame) (text : Source) (l : Locals) :
    ValueExpr → FullResult
  | .invalid => fullInvalid
  | .localVar n => l.result n
  | .read reader p => calls.read f text reader (p.eval c text l)
  | .signed p => calls.signed f text (p.eval c text l) l.allowSign
  | .tail v level => calls.tail f text (l.result v) (level.eval l.level)
  | .fold v level => calls.fold f text (l.result v) (level.eval l.level)
  | .tailModel v level => calls.tailModel f text (l.result v) (level.eval l.level)
  | .absolute v => c.unary (v.eval c calls f text l) 97
  | .binary left right op => c.binary (left.eval c calls f text l) (right.eval c calls f text l)
      (c.lowercase (Cursor.byteAt text (op.eval c text l)))
  | .choose test yes no | .elseIf test yes no =>
      if test.eval c text l then yes.eval c calls f text l else no.eval c calls f text l
  | .group v => v.eval c calls f text l

inductive LocalDecl
  | cursor (name : CursorName) (value : CursorTerm)
  | result (name : ResultName) (value : ValueExpr)

def LocalDecl.render : LocalDecl → List String
  | .cursor n v => [n.name, ":", "constant", "literal_position", ":="] ++ v.render ++ [";"]
  | .result n v => [n.name, ":", "constant", "scalar_expressions", ".", "expression_result", ":="] ++ v.render ++ [";"]

def LocalDecl.eval (c : PrimitiveCalls) (calls : ReaderCalls frame) (f : frame) (text : Source) (l : Locals) :
    LocalDecl → Locals
  | .cursor n v => l.atCursor n (v.eval c text l)
  | .result n v => l.atResult n (v.eval c calls f text l)

structure Body where
  declarations : List LocalDecl
  result : ValueExpr

def Body.render (body : Body) : List String :=
  ["declare"] ++ body.declarations.flatMap LocalDecl.render ++ ["begin", "("] ++ body.result.render ++ [")"]

def Body.eval (body : Body) (c : PrimitiveCalls) (calls : ReaderCalls frame) (f : frame) (text : Source) (l : Locals) : FullResult :=
  body.result.eval c calls f text (body.declarations.foldl (LocalDecl.eval c calls f text) l)

end Silver.ScalarExpression.Native.OutputReader
