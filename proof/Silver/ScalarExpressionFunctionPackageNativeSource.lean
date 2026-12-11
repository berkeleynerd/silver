module

public import Silver.ScalarExpressionFunctionPackageOrdinaryNative
public import Silver.ScalarCallRoutineCatalogNative

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed SourceBridge
open ApplicationPackages ApplicationPackageBodies ApplicationPackageDeclarations

def OrdinaryTree.render : OrdinaryTree → List String
  | .locals next => expectedTokens "while Take_Token (Text, Frame.Position, Begin_Keyword) = 0 loop" ++
      expectedTokens "pragma Loop_Invariant (Valid_State (Text, Frame) and then Frame.Position > 0); pragma Loop_Variant (Increases => Frame.Position);" ++
      expectedTokens "Before := Frame.Position; First := Skip_At (Text, Frame.Position); Last := Name_After (Text, First);" ++
      expectedTokens "if Item.Count > 0 and then (for some I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 => Packages.Same_Name (Text, (First, Last), Info.Parameters (I).Body_Name)) then Globals := Invalid_State; return; end if;" ++
      expectedTokens "Object := Package_Object_At (Text, Frame, Info, Local => True, Catalog => Catalog); if Object.Frame.Position <= Before then Globals := Invalid_State; return; end if;" ++
      expectedTokens "Reads := Packages.Union (Reads, Object.Reads); Frame := Object.Frame; end loop;" ++ next.render
  | .beginBody next => expectedTokens "Frame.Position := Take_Token (Text, Frame.Position, Begin_Keyword);" ++ next.render
  | .outputs next => expectedTokens "if Item.Count > 0 then for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop" ++
      expectedTokens "pragma Loop_Invariant (Valid_State (Text, Frame) and then Frame.Position > 0); Formal := Info.Parameters (I); if Formal.Mode = Procedures.Output then" ++
      expectedTokens "if not Packages.Valid_Name (Text, Formal.Body_Name) then Globals := Invalid_State; return; end if; First := Skip_At (Text, Frame.Position); Last := Name_After (Text, First);" ++
      expectedTokens "if not Packages.Same_Name (Text, (First, Last), Formal.Body_Name) then Globals := Invalid_State; return; end if; Value_First := Take_Token (Text, Last, Assignment);" ++
      expectedTokens "declare Context : constant Body_Context := (Context_Of ((Frame, False, False)) with delta Declaration_Count => 0); begin" ++
      expectedTokens "declare Value : constant Input_Result := Read_Function_Input (Text, Context, Value_First, Initial_Flow (Context), Catalog, (Formal.Body_Name.First, Formal.Body_Name.After, Formal.Kind, Formal.Bounds, 0)," ++
      expectedTokens "Ordinary_Input, Array_Bindings.Empty_Values); begin Value_After := Value.After; Reads := Packages.Union (Reads, Value.Reads.State_Reads); end;" ++
      expectedTokens "end; Following := Take_Token (Text, Value_After, Semicolon); if Following <= Frame.Position then Globals := Invalid_State; return; end if; Frame.Position := Following;" ++
      expectedTokens "Initialized := True; end if; end loop;" ++
      expectedTokens "for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop" ++
      expectedTokens "Formal := Info.Parameters (I); if Formal.Mode = Procedures.Output then if not Packages.Valid_Name (Text, Formal.Body_Name) then Globals := Invalid_State; return; end if;" ++
      expectedTokens "Mark := (Formal.Body_Type_Name, Formal.Body_Type_Name.After, Formal.Kind, Formal.Bounds, Formal.Type_Identity);" ++
      expectedTokens "Append_Package_Formal (Frame, Formal.Body_Name, Mark, Formal.Mode); if Frame.Position = 0 then Globals := Invalid_State; return; end if; end if; end loop; end if;" ++ next.render
  | .valid next => expectedTokens "if not Valid_State (Text, Frame) then Globals := Invalid_State; return; end if;" ++ next.render
  | .statements => expectedTokens "declare Context : constant Body_Context := (Context_Of ((Frame, Initialized, False), Procedure_Effects => Item.Kind = Packages.Procedure_Routine) with delta Declaration_Count => 0);" ++
      expectedTokens "Input : Application_Scan := Application_Of (Body_Of ((Frame, Initialized, False), Procedure_Effects => Item.Kind = Packages.Procedure_Routine)); Input_Count : constant Scalar_Expressions.Binding_Count := Input.Count; Result : Application_Scan (Input_Count);" ++
      expectedTokens "begin Input.Allow_Procedure_Calls := Item.Kind = Packages.Procedure_Routine; Input.Scan.Reads.State_Reads := Reads;" ++
      expectedTokens "Result := Application_Tail (Text, Context, Input, (if Item.Kind = Packages.Function_Routine then Return_Only else End_Only), Item.Kind = Packages.Procedure_Routine and then not Initialized, Catalog, Procedures.Empty_Metadata);" ++
      expectedTokens "if Result.Scan.Position = 0 then Globals := Invalid_State; return; end if; if Item.Kind = Packages.Function_Routine then" ++
      expectedTokens "declare Value : constant Input_Result := Function_Return (Text, Context, Result.Scan, (0, Item.Result_Kind, Item.Result_Bounds, 0), Catalog); begin" ++
      expectedTokens "Value_After := Value.After; Result.Scan.Reads := Scalar_Expressions.Union_Reads (Result.Scan.Reads, Value.Reads); end;" ++
      expectedTokens "Result.Scan.Position := Take_Token (Text, Value_After, Semicolon); if Result.Scan.Position = 0 or else Result.Scan.Writes /= Packages.Empty_State_Set then Globals := Invalid_State; return; end if; end if;" ++
      expectedTokens "First := Skip_At (Text, Take_Token (Text, Result.Scan.Position, End_Keyword)); Last := Name_After (Text, First); Following := Take_Token (Text, Last, Semicolon);" ++
      expectedTokens "if Following <= Original or else not Packages.Same_Name (Text, (First, Last), Item.Body_Name) then Globals := Invalid_State; return; end if;" ++
      expectedTokens "if Item.Kind = Packages.Procedure_Routine then Item.Effects := Completed_Effects (Result.Scan); Info.Direct_Uses := Names.Union (Info.Direct_Uses, Item.Effects.Direct_Uses); end if;" ++
      expectedTokens "Item.May_Read := Result.Scan.Reads.State_Reads; Item.May_Write := Result.Scan.Writes; Item.Assigned := Result.Scan.Assigned; end;"

inductive Arm
  | expression
  | ordinary (program : OrdinaryTree)

def Arm.render : Arm → List String
  | .expression => expectedTokens "declare Context : constant Body_Context := (Context_Of ((Frame, False, False)) with delta Declaration_Count => 0);" ++
      expectedTokens "Value : constant Input_Result := Expression_Body (Text, Context, Frame.Position, (0, Item.Result_Kind, Item.Result_Bounds, 0), Catalog); begin" ++
      expectedTokens "if Value.After <= Original then Globals := Invalid_State; return; end if; Following := Value.After;" ++
      expectedTokens "Item.May_Read := Value.Reads.State_Reads; Item.May_Write := Packages.Empty_State_Set; Item.Assigned := False; end;"
  | .ordinary program => program.render

def Arm.eval (expression : RunExpression) (calls : OrdinaryCalls) (text : Source)
    (globals : ParserState) (h : PackageHeader) : Arm → Option ArmResult
  | .expression => expressionResult globals (expression text h.context h.frame.position (mark h) h.catalog)
  | .ordinary program => program.eval calls text globals h h.catalog {frame := h.frame}

structure Choice where
  expression : Arm
  ordinary : Arm

def Choice.render (s : Choice) : List String :=
  expectedTokens "if Item.Kind = Packages.Function_Routine and then Take_Token (Text, Frame.Position, Left_Parenthesis) /= 0 then" ++ s.expression.render ++ ["else"] ++ s.ordinary.render ++ expectedTokens "end if;"

def Choice.eval (s : Choice) (expression : RunExpression) (calls : OrdinaryCalls) (text : Source)
    (globals : ParserState) (h : PackageHeader) : Option ArmResult :=
  (if selected text h then s.expression else s.ordinary).eval expression calls text globals h

def implementation : Choice := ⟨.expression, .ordinary ordinaryTree⟩

/-- The native declarations and prefix are the original previously interpreted
trees: the signature writes Info before all subsequent failures. The new block
selects either the expression result or the ordinary locals/output/body scan. -/
def prefixTokens : List String :=
  ApplicationPackageCompletion.Native.declarations.flatMap (ApplicationNative.Declaration.render
    (Fn := ApplicationPackageCompletion.Native.Fn) ApplicationPackageCompletion.Native.functionNames) ++ ["begin"] ++
    ApplicationPackageProcedure.Command.render (Fn := ApplicationPackageCompletion.Native.Fn)
      ApplicationPackageCompletion.Native.functionNames ApplicationPackageCompletion.Native.prefixCommands

def bodyTokens : List String := prefixTokens ++
    expectedTokens "declare Catalog : constant Function_Catalog := Package_Catalog (Frame, Info, Item); begin" ++ implementation.render ++ expectedTokens "Item.Body_After := Following; Info.Routines (Index) := Item; Info.Completed := Index;" ++
      expectedTokens "Info.Assigned := Info.Assigned or Item.Assigned; Globals.Position := Following; end;" ++
      expectedTokens "end Package_Completion_At;"

structure Checked (tokens : List String) : Prop where
  header : procedureHeader "package_completion_at" "is" tokens = some ApplicationPackageBodies.SourceChecks.completionHeader
  body : ApplicationPackageBodies.SourceChecks.ordinaryProcedure "package_completion_at" tokens = some bodyTokens

def run (expression : RunExpression) (calls : OrdinaryCalls) (text : Source) (globals : ParserState)
    (before : PackageBindings.Metadata) : CompletionResult :=
  let h := packageHeader text globals before
  if before.completed ≥ before.routines.length then completionFailed before else
  if h.signature.header.position = 0 then completionFailed h.signature.info else
  if formalRangeRejected h.signature.info h.item then completionFailed h.signature.info else
  if h.frame.position = 0 then completionFailed h.signature.info else
  complete h globals (implementation.eval expression calls text globals h)

theorem run_dispatch (expression : RunExpression) (calls : OrdinaryCalls) (text : Source)
    (globals : ParserState) (before : PackageBindings.Metadata) :
    run expression calls text globals before = dispatch text globals before expression (ordinaryBody calls) := by
  simp only [run, dispatch, Choice.eval, implementation, ordinaryBody]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem accepted_arm {expression calls text globals before}
    (success : (run expression calls text globals before).globals.position ≠ 0) :
    let h := packageHeader text globals before
    before.completed < before.routines.length ∧ h.signature.header.position ≠ 0 ∧
      formalRangeRejected h.signature.info h.item = false ∧ h.frame.position ≠ 0 ∧
      ∃ arm, implementation.eval expression calls text globals h = some arm ∧
        run expression calls text globals before = arm.install h globals := by
  dsimp only
  dsimp only [run] at success ⊢
  split at success
  · exact False.elim (success rfl)
  · rename_i room
    rw [ite_eq_right room]
    split at success
    · exact False.elim (success rfl)
    · rename_i signed
      rw [ite_eq_right signed]
      split at success
      · exact False.elim (success rfl)
      · rename_i formals
        rw [ite_eq_right formals]
        split at success
        · exact False.elim (success rfl)
        · rename_i framed
          rw [ite_eq_right framed]
          refine ⟨Nat.lt_of_not_ge room, signed, Bool.eq_false_iff.mpr formals, framed, ?_⟩
          cases parsed : implementation.eval expression calls text globals (packageHeader text globals before) with
          | none => rw [parsed] at success; exact False.elim (success rfl)
          | some arm => exact ⟨arm, rfl, rfl⟩

theorem ordinary_completion {expression calls text globals before}
    (ordinary : ¬selected text (packageHeader text globals before))
    (success : (run expression calls text globals before).globals.position ≠ 0) :
    let h := packageHeader text globals before
    ∃ arm locals ready returned,
      enteredLocals calls text h h.catalog {frame := h.frame} = some locals ∧
      installOutputs calls text h h.catalog (begun calls text locals) = some ready ∧
      calls.primitives.validState text ready.frame = true ∧
      checkedReturn calls text h.catalog h (completionContextOf calls.primitives ready (decide (h.item.kind = .procedure))) (bodyScan calls text h h.catalog ready) = some returned ∧
      checkedEnding calls text globals h returned = some arm ∧
      run expression calls text globals before = arm.install h globals := by
  obtain ⟨_, _, _, _, arm, parsed, result⟩ := accepted_arm success
  change (if selected text (packageHeader text globals before) then Arm.expression else .ordinary ordinaryTree).eval
    expression calls text globals (packageHeader text globals before) = some arm at parsed
  rw [ite_eq_right ordinary] at parsed
  obtain ⟨locals, ready, returned, prior, initialized, valid, tail, closing⟩ := ordinary_source parsed
  exact ⟨arm, locals, ready, returned, prior, initialized, valid, tail, closing, result⟩

/-- The source-selected expression body and native completion return exactly
the same parser state, metadata and read mask, for rejected and accepted bodies. -/
theorem source_expression_dispatch {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {prior : Prefix} (calls : OrdinaryCalls) (original : file.Valid) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed) (started : file.first ≤ globals.position)
    (eligible : (packageHeader file.prefixBytes globals info).Eligible file.prefixBytes info) :
    let h := packageHeader file.prefixBytes globals info
    let expression := reachedExpression file h prior valid (packageHeader_frame valid framed typed)
    run expression calls file.prefixBytes globals info =
      (readMatchedPackageCompletion file globals info prior valid framed typed).getD (completionFailed h.signature.info) := by
  dsimp only
  rw [run_dispatch]
  exact reached_dispatch original valid framed typed started eligible

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
