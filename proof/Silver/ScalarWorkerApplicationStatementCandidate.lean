module

public import Silver.ScalarWorkerApplicationStatementSource
meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource

open Compose Predicate SourceBridge ApplicationNative ApplicationPackages ApplicationPackageBodies Loop.Program

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem renderedConditional : renderConditional conditional = Source.conditional := by
  simp only [renderConditional, conditional, GuardReads.render, ConditionFlow.render,
    Source.conditional, Source.readGuard, Source.retained, Statement.Native.armExit,
    Statement.Native.close, Statement.Native.closeToken, Statement.Native.invalid,
    ApplicationPackageBodies.Statements.Command.list, List.foldr, List.flatMap_cons, List.flatMap_nil,
    ApplicationPackageBodies.Statements.Command.render, ApplicationPackageBodies.Statements.Command.renderElse,
    ApplicationNative.Command.render]
  decide +kernel

private theorem countedReads :
    expectedTokens "Result.Scan.Reads := Scalar_Expressions.Union_Reads (Result.Scan.Reads, Scalar_Expressions.Union_Reads (Low.Reads, High.Reads)); Result.Scan.Position := Take_Token (Text, High.After, Loop_Keyword);" =
      expectedTokens "Result.Scan.Reads :=" ++
      ReadMask.render resultScan (.union .incoming (.union .low .high)) ++
      expectedTokens "; Result.Scan.Position := Take_Token (Text, High.After, Loop_Keyword);" := by
  simp only [ReadMask.render, resultScan]
  decide +kernel

private theorem renderedHeader : renderHeader Loop.Program.header =
    Source.retained Statement.Native.forBinder ++ ["if"] ++ Source.binder ++
    expectedTokens "then return Invalid_Application (Input); end if; if Take_Token (Text, Last, Of_Keyword) /= 0 then" ++
    Source.retained Statement.Native.arrayCommands ++ ["else"] ++ Source.counted ++ expectedTokens "end if;" := by
  have binder := show expectedTokens "then return Invalid_Application (Input); end if; if Take_Token (Text, Last, Of_Keyword) /= 0 then" =
      expectedTokens "then return Invalid_Application (Input); end if;" ++
      expectedTokens "if Take_Token (Text, Last, Of_Keyword) /= 0 then" by decide +kernel
  have start := show expectedTokens "else Start := Take_Token (Text, Last, In_Keyword); if Take_Token (Text, Start, Reverse_Keyword) /= 0 then Start := Take_Token (Text, Start, Reverse_Keyword); end if; declare" =
      ["else"] ++ expectedTokens "Start := Take_Token (Text, Last, In_Keyword); if Take_Token (Text, Start, Reverse_Keyword) /= 0 then Start := Take_Token (Text, Start, Reverse_Keyword); end if; declare" by decide +kernel
  have shape := show expectedTokens "begin if Shape.After /= 0 then Result.Scan.Position := Take_Token (Text, Shape.After, Loop_Keyword); Bounds := Shape.Bounds; Definite := True; else" =
      ["begin"] ++ expectedTokens "if Shape.After /= 0 then Result.Scan.Position := Take_Token (Text, Shape.After, Loop_Keyword); Bounds := Shape.Bounds; Definite := True; else" by decide +kernel
  have definite := show expectedTokens "Definite := not Scalars.Is_Empty (Low.Bounds) and then not Scalars.Is_Empty (High.Bounds) and then Low.Bounds.Upper <= High.Bounds.Lower; end if; end;" =
      expectedTokens "Definite := not Scalars.Is_Empty (Low.Bounds) and then not Scalars.Is_Empty (High.Bounds) and then Low.Bounds.Upper <= High.Bounds.Lower;" ++
      expectedTokens "end if;" ++ expectedTokens "end;" by decide +kernel
  have closing := show expectedTokens "end; end if;" =
      expectedTokens "end;" ++ expectedTokens "end if;" by decide +kernel
  simp only [Loop.Program.header, renderHeader, Source.counted, binder, start, shape, countedReads,
    definite, closing, List.append_assoc]

private theorem enterCopies :
    expectedTokens "Inside.Allow_Procedure_Calls := Result.Allow_Procedure_Calls; Inside.Acquires_Protected := Result.Acquires_Protected; Inside.Scan.Reads := Result.Scan.Reads; Inside.Scan.Writes := Result.Scan.Writes; Inside.Scan.Direct_Uses := Result.Scan.Direct_Uses; Inside.Scan.Called_Uses := Result.Scan.Called_Uses; Inside.Scan.Output_On_Invalid := Result.Scan.Output_On_Invalid;" =
      expectedTokens "Inside.Allow_Procedure_Calls := Result.Allow_Procedure_Calls;" ++
      expectedTokens "Inside.Acquires_Protected := Result.Acquires_Protected;" ++
      renderCopies [.reads, .writes, .directUses, .calledUses, .outputOnInvalid] resultScan insideScan := by
  simp only [renderCopies, MaskField.name, resultScan, insideScan, List.flatMap_cons, List.flatMap_nil]
  decide +kernel

private theorem exitCopies :
    expectedTokens "Result.Scan.Reads := Inside.Scan.Reads; Result.Scan.Writes := Inside.Scan.Writes; Result.Scan.Direct_Uses := Inside.Scan.Direct_Uses; Result.Acquires_Protected := Inside.Acquires_Protected; Result.Scan.Called_Uses := Inside.Scan.Called_Uses; Result.Scan.Output_On_Invalid := Inside.Scan.Output_On_Invalid;" =
      (renderCopies [.reads, .writes, .directUses] insideScan resultScan ++
        expectedTokens "Result.Acquires_Protected := Inside.Acquires_Protected;" ++
        renderCopies [.calledUses, .outputOnInvalid] insideScan resultScan) := by
  simp only [renderCopies, MaskField.name, resultScan, insideScan, List.flatMap_cons, List.flatMap_nil]
  decide +kernel

private theorem loopChild : ChildSite.loop.render =
    expectedTokens "Inside := Application_Tail (Text, Inner, Inside," ++ [BodyNative.stopName .endOnly] ++
    expectedTokens ", True, Catalog, Procedure_Catalog);" := by decide +kernel

private theorem loopFooter :
    [ShellToken.word "end", .word "loop", .symbol ";"].flatMap (fun t => Source.retained (Statement.Native.closeToken t)) =
      Source.retained (Statement.Native.close "loop") := by
  simp only [Source.retained, Statement.Native.close, Statement.Native.closeToken,
    ApplicationPackageBodies.Statements.Command.list, List.foldr, List.flatMap_cons, List.flatMap_nil,
    ApplicationPackageBodies.Statements.Command.render] <;> decide +kernel

/-- The two renderings retain the same native command blocks. Abstracting those
blocks makes reassociation independent of their token counts. -/
private theorem assembleLoop
    (decls extend copyCursor copyFlags prepare copyValues iterator moveCursor moveFlags returnPath : List String)
    {opening forBinder binder array counted closing footer : List String}
    (opened : opening = forBinder ++ ["if"] ++ binder ++
      expectedTokens "then return Invalid_Application (Input); end if; if Take_Token (Text, Last, Of_Keyword) /= 0 then" ++
      array ++ ["else"] ++ counted ++ expectedTokens "end if;")
    (closed : closing = footer) :
    expectedTokens "if Catalog.Role = Protected_Action then return Invalid_Application (Input); end if;" ++ opening ++
      expectedTokens "if Result.Scan.Position <= Input.Scan.Position then return Invalid_Application (Input); end if; Widen_Into (Context, Result.Scan.Facts); pragma Assert (Static => Valid_Flow (Context, Result.Scan.Facts)); declare" ++
      decls ++ ["begin"] ++ extend ++ copyCursor ++ copyFlags ++
      expectedTokens "Inside.Allow_Procedure_Calls := Result.Allow_Procedure_Calls;" ++
      expectedTokens "Inside.Acquires_Protected := Result.Acquires_Protected;" ++
      renderCopies [.reads, .writes, .directUses, .calledUses, .outputOnInvalid] resultScan insideScan ++ prepare ++ copyValues ++ iterator ++
      expectedTokens "Inside := Application_Tail (Text, Inner, Inside," ++ [BodyNative.stopName .endOnly] ++
      expectedTokens ", True, Catalog, Procedure_Catalog); if Inside.Scan.Position = 0 then return Invalid_Application (Input); end if;" ++
      moveCursor ++ moveFlags ++ (renderCopies [.reads, .writes, .directUses] insideScan resultScan ++
        expectedTokens "Result.Acquires_Protected := Inside.Acquires_Protected;" ++
        renderCopies [.calledUses, .outputOnInvalid] insideScan resultScan) ++ returnPath ++ ["end", ";"] ++ closing =
    expectedTokens "if Catalog.Role = Protected_Action then return Invalid_Application (Input); end if;" ++
    forBinder ++ ["if"] ++ binder ++
      expectedTokens "then return Invalid_Application (Input); end if; if Take_Token (Text, Last, Of_Keyword) /= 0 then" ++
      array ++ ["else"] ++ counted ++
      expectedTokens "end if; if Result.Scan.Position <= Input.Scan.Position then return Invalid_Application (Input); end if; Widen_Into (Context, Result.Scan.Facts); pragma Assert (Static => Valid_Flow (Context, Result.Scan.Facts)); declare" ++
      decls ++ ["begin"] ++
      (extend ++ copyCursor ++ copyFlags ++
        expectedTokens "Inside.Allow_Procedure_Calls := Result.Allow_Procedure_Calls; Inside.Acquires_Protected := Result.Acquires_Protected; Inside.Scan.Reads := Result.Scan.Reads; Inside.Scan.Writes := Result.Scan.Writes; Inside.Scan.Direct_Uses := Result.Scan.Direct_Uses; Inside.Scan.Called_Uses := Result.Scan.Called_Uses; Inside.Scan.Output_On_Invalid := Result.Scan.Output_On_Invalid;" ++
        prepare ++ copyValues ++ iterator ++ ChildSite.loop.render ++
        expectedTokens "if Inside.Scan.Position = 0 then return Invalid_Application (Input); end if;" ++ moveCursor ++ moveFlags ++
        expectedTokens "Result.Scan.Reads := Inside.Scan.Reads; Result.Scan.Writes := Inside.Scan.Writes; Result.Scan.Direct_Uses := Inside.Scan.Direct_Uses; Result.Acquires_Protected := Inside.Acquires_Protected; Result.Scan.Called_Uses := Inside.Scan.Called_Uses; Result.Scan.Output_On_Invalid := Inside.Scan.Output_On_Invalid;" ++ returnPath) ++
      ["end", ";"] ++ footer := by
  have progress := show expectedTokens "end if; if Result.Scan.Position <= Input.Scan.Position then return Invalid_Application (Input); end if; Widen_Into (Context, Result.Scan.Facts); pragma Assert (Static => Valid_Flow (Context, Result.Scan.Facts)); declare" =
      expectedTokens "end if;" ++
      expectedTokens "if Result.Scan.Position <= Input.Scan.Position then return Invalid_Application (Input); end if; Widen_Into (Context, Result.Scan.Facts); pragma Assert (Static => Valid_Flow (Context, Result.Scan.Facts)); declare" by decide +kernel
  have childReturn := show expectedTokens ", True, Catalog, Procedure_Catalog); if Inside.Scan.Position = 0 then return Invalid_Application (Input); end if;" =
      expectedTokens ", True, Catalog, Procedure_Catalog);" ++
      expectedTokens "if Inside.Scan.Position = 0 then return Invalid_Application (Input); end if;" by decide +kernel
  simp only [opened, closed, progress, enterCopies, exitCopies, loopChild, childReturn, List.append_assoc]

private theorem renderedLoop : renderLoop Loop.Program.body = Source.loop := by
  kernel_exact (assembleLoop (Statement.Native.innerDeclarations.flatMap (Declaration.render Statement.Native.names))
    (Source.retained Statement.Native.extendInner) (Source.retained Statement.Native.copyCursor)
    (Source.retained Statement.Native.copyFlags) (Source.retained Statement.Native.prepareValues)
    (Source.retained Statement.Native.copyValues) (Source.retained Statement.Native.setIterator)
    (Source.retained (Statement.Native.moveCursor Statement.Native.scan Statement.Native.insideScan))
    (Source.retained (Statement.Native.moveFlags Statement.Native.scan Statement.Native.insideScan))
    (Source.retained Statement.Native.returnPath) renderedHeader loopFooter)

private theorem rendered : tokens dispatch = Source.statement := by
  have opening : expectedTokens "begin if Input.Scan.Position = 0 then return Invalid_Application (Input); end if; if" =
      expectedTokens "begin if Input.Scan.Position = 0 then return Invalid_Application (Input); end if;" ++ ["if"] := by
    decide +kernel
  have basic : expectedTokens "else return Application_Basic (Text, Context, Input, Catalog, Procedure_Catalog); end if;" =
      ["else"] ++ expectedTokens "return Application_Basic (Text, Context, Input, Catalog, Procedure_Catalog);" ++
        ["end", "if", ";"] := by
    decide +kernel
  simp only [tokens, dispatch, Dispatch.render, Action.render, Source.statement, renderedConditional, renderedLoop,
    opening, basic, List.append_assoc, List.cons_append, List.nil_append, Bool.false_eq_true, ↓reduceIte]

theorem checked {source} (declared : Source.Checked source) : Checked source :=
  ⟨declared, declared.body.trans (congrArg some rendered.symm)⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource
