module

public import Silver.ScalarWorkerLoopSourceTree

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource
open Compose Predicate SourceBridge ApplicationNative ApplicationPackages ApplicationPackageBodies Loop.Program

def resultScan := ["result", ".", "scan"]
def insideScan := ["inside", ".", "scan"]

/-- Application_Statement spells the same iterator decisions using Start
for the operand cursor, Last for the binder end and the package catalogue's
library name for its additional shadowing check. -/
def renderHeader : Loop.Program.Header → List String
  | .binder next =>
    Source.retained Statement.Native.forBinder ++ ["if"] ++ Source.binder ++
    expectedTokens "then return Invalid_Application (Input); end if;" ++ renderHeader next
  | .iterable other =>
    expectedTokens "if Take_Token (Text, Last, Of_Keyword) /= 0 then" ++ Source.retained Statement.Native.arrayCommands ++
    expectedTokens "else Start := Take_Token (Text, Last, In_Keyword); if Take_Token (Text, Start, Reverse_Keyword) /= 0 then Start := Take_Token (Text, Start, Reverse_Keyword); end if; declare" ++
    Statement.Native.shapeDeclaration.render Statement.Native.names ++ ["begin"] ++ renderHeader other ++
    expectedTokens "end; end if;"
  | .range other =>
    expectedTokens "if Shape.After /= 0 then Result.Scan.Position := Take_Token (Text, Shape.After, Loop_Keyword); Bounds := Shape.Bounds; Definite := True; else" ++
    renderHeader other ++ expectedTokens "end if;"
  | .counted mask =>
    Source.readBound "low" ["start"] ++ Source.readBound "high" (expectedTokens "Take_Token (Text, Low.After, Range_Delimiter)") ++
    expectedTokens "Result.Scan.Reads :=" ++ mask.render resultScan ++
    expectedTokens "; Result.Scan.Position := Take_Token (Text, High.After, Loop_Keyword);" ++
    expectedTokens "Bounds := (if Scalars.Is_Empty (Low.Bounds) or else Scalars.Is_Empty (High.Bounds) then Scalars.Empty else Scalars.Normalize ((Low.Bounds.Lower, High.Bounds.Upper)));" ++
    expectedTokens "Definite := not Scalars.Is_Empty (Low.Bounds) and then not Scalars.Is_Empty (High.Bounds) and then Low.Bounds.Upper <= High.Bounds.Lower;"

def renderLoop (tree : Loop.Program.Body) : List String :=
  expectedTokens "if Catalog.Role = Protected_Action then return Invalid_Application (Input); end if;" ++
  renderHeader tree.opening ++
  expectedTokens "if Result.Scan.Position <= Input.Scan.Position then return Invalid_Application (Input); end if; Widen_Into (Context, Result.Scan.Facts); pragma Assert (Static => Valid_Flow (Context, Result.Scan.Facts)); declare" ++
  Statement.Native.innerDeclarations.flatMap (Declaration.render Statement.Native.names) ++ ["begin"] ++
  Source.retained Statement.Native.extendInner ++ Source.retained Statement.Native.copyCursor ++ Source.retained Statement.Native.copyFlags ++
  expectedTokens "Inside.Allow_Procedure_Calls := Result.Allow_Procedure_Calls;" ++
  expectedTokens "Inside.Acquires_Protected := Result.Acquires_Protected;" ++ renderCopies tree.enterMasks resultScan insideScan ++
  Source.retained Statement.Native.prepareValues ++ Source.retained Statement.Native.copyValues ++ Source.retained Statement.Native.setIterator ++
  expectedTokens "Inside := Application_Tail (Text, Inner, Inside," ++ [BodyNative.stopName tree.childStop] ++
  expectedTokens ", True, Catalog, Procedure_Catalog); if Inside.Scan.Position = 0 then return Invalid_Application (Input); end if;" ++
  Source.retained (Statement.Native.moveCursor Statement.Native.scan Statement.Native.insideScan) ++
  Source.retained (Statement.Native.moveFlags Statement.Native.scan Statement.Native.insideScan) ++
  (renderCopies (tree.exitMasks.take 3) insideScan resultScan ++
    expectedTokens "Result.Acquires_Protected := Inside.Acquires_Protected;" ++
    renderCopies (tree.exitMasks.drop 3) insideScan resultScan) ++ Source.retained Statement.Native.returnPath ++ ["end", ";"] ++
  tree.footer.flatMap (fun t => Source.retained (Statement.Native.closeToken t))

inductive GuardReads | saved | condition | union (a b : GuardReads)

def GuardReads.render : GuardReads → List String
  | .saved => expectedTokens "Result.Scan.Reads"
  | .condition => expectedTokens "Condition.Reads"
  | .union a b => expectedTokens "Scalar_Expressions.Union_Reads (" ++ a.render ++ [","] ++ b.render ++ [")"]

def GuardReads.eval (input : ApplicationScan) (test : Guard.Result) : GuardReads → ScalarReadEffects.ReadEffect
  | .saved => input.readEffect
  | .condition => test.2
  | .union a b => ScalarReadEffects.unionReads (a.eval input test) (b.eval input test)

inductive ConditionFlow | whenTrue | whenFalse

def ConditionFlow.render : ConditionFlow → List String
  | .whenTrue => expectedTokens "Condition.When_True"
  | .whenFalse => expectedTokens "Condition.When_False"

def ConditionFlow.eval (raw : Guard.Result) : ConditionFlow → ActiveFlow
  | .whenTrue => raw.1.whenTrue
  | .whenFalse => raw.1.whenFalse

structure Conditional where
  effects : GuardReads
  taken : ConditionFlow
  next : ConditionFlow
  arm : ChildSite
  alternative : ChildSite
  footer : List ShellToken

def conditional : Conditional := ⟨.union .saved .condition, .whenTrue, .whenFalse, .arm, .alternative,
  [.word "end", .word "if", .symbol ";"]⟩

def renderConditional (c : Conditional) : List String :=
  expectedTokens "Result.Scan.Position := Take_Token (Text, Result.Scan.Position, If_Keyword); loop" ++
  expectedTokens "pragma Loop_Invariant (Valid_Body (Text, Context, Result.Scan)); pragma Loop_Invariant (Valid_Flow (Context, Yes));" ++
  expectedTokens "pragma Loop_Invariant (Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls); pragma Loop_Invariant (Result.Scan.Position > Input.Scan.Position); pragma Loop_Variant (Increases => Result.Scan.Position);" ++
  expectedTokens "Start := Result.Scan.Position; Read_Condition_Into (Text, Context, Start, Result.Scan.Facts, Condition, Catalog => Catalog);" ++
  expectedTokens "if Condition.After = 0 then return Invalid_Application (Input); end if; Result.Scan.Reads :=" ++ c.effects.render ++
  expectedTokens "; Result.Scan.Position := Take_Token (Text, Condition.After, Then_Keyword); Result.Scan.Facts :=" ++ c.taken.render ++
  expectedTokens "; if Result.Scan.Position <= Start then return Invalid_Application (Input); end if;" ++ c.arm.render ++
  expectedTokens "if Result.Scan.Position = 0 then return Invalid_Application (Input); end if;" ++
  expectedTokens "if Have_Yes then Lemma_Joined_Flow (Context, Yes, Result.Scan.Facts); Join_Into (Yes, Result.Scan.Facts); else Yes := Result.Scan.Facts; Have_Yes := True; end if; Result.Scan.Facts :=" ++ c.next.render ++
  expectedTokens "; exit when Take_Token (Text, Result.Scan.Position, Elsif_Keyword) = 0; Result.Scan.Position := Take_Token (Text, Result.Scan.Position, Elsif_Keyword); if Result.Scan.Position <= Start then return Invalid_Application (Input); end if; end loop;" ++
  expectedTokens "if Take_Token (Text, Result.Scan.Position, Else_Keyword) /= 0 then Result.Scan.Position := Take_Token (Text, Result.Scan.Position, Else_Keyword);" ++ c.alternative.render ++
  expectedTokens "end if; if Result.Scan.Position = 0 then return Invalid_Application (Input); end if; Lemma_Joined_Flow (Context, Result.Scan.Facts, Yes); Join_Into (Result.Scan.Facts, Yes);" ++
  c.footer.flatMap (fun t => Source.retained (Statement.Native.closeToken t))

inductive Action | branched (arms : Conditional) | iteration (loop : Loop.Program.Body) | basic
inductive Dispatch | selected (keyword : Keyword) (action : Action) (otherwise : Dispatch) | perform (action : Action)

def dispatch := Dispatch.selected .conditional (.branched conditional) (.selected .loop (.iteration Loop.Program.body) (.perform .basic))

def Action.render : Action → List String
  | .branched c => renderConditional c
  | .iteration loop => renderLoop loop
  | .basic => expectedTokens "return Application_Basic (Text, Context, Input, Catalog, Procedure_Catalog);"

def Dispatch.render (first : Bool) : Dispatch → List String
  | .selected key action other =>
    [if first then "if" else "elsif"] ++ key.test ++ ["then"] ++ action.render ++ other.render false
  | .perform action => ["else"] ++ action.render ++ ["end", "if", ";"]

def tokens (tree : Dispatch) : List String :=
  Statement.Native.declarations.flatMap (Declaration.render Statement.Native.names) ++
  expectedTokens "begin if Input.Scan.Position = 0 then return Invalid_Application (Input); end if;" ++ tree.render true ++
  expectedTokens "if Result.Scan.Position <= Input.Scan.Position or else not Valid_Body (Text, Context, Result.Scan) then return Invalid_Application (Input); end if; return Result; end Application_Statement;"


structure Checked (source : List String) : Prop where
  declaration : Source.Checked source
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "application_statement" source = some (tokens dispatch)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource
