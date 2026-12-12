module

public import Silver.ProtectedCompletion

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion.Native
open SourceBridge (expectedTokens)

def prefixTokens : List String := [
  "      Original : constant Literal_Position := Globals.Position;",
  "      Header, Frame : Parser_State;",
  "      Item : Packages.Routine;",
  "      Object : Package_Object_Result;",
  "      Reads : Packages.State_Set := Packages.Empty_State_Set;",
  "      Formal : Packages.Formal;",
  "      Mark : Package_Type_Result;",
  "      Index : Packages.Routine_Count_Type;",
  "      First, Last, Value_First, Value_After, Following, Before : Literal_Position;",
  "      Initialized, Prefix_Acquires : Boolean := False;",
  "      Prefix_Callees : Packages.Routine_Set := Packages.Empty_Routine_Set;",
  "   begin",
  "      if Info.Completed >= Info.Routine_Count then Globals := Invalid_State; return; end if;",
  "      Index := Info.Completed + 1;",
  "      Package_Signature_At (Text, Globals, Info, True, Header);",
  "      if Header.Position = 0 then Globals := Invalid_State; return; end if;",
  "      Item := Info.Routines (Index);",
  "      if Item.Count > 0 and then",
  "        (Item.Formal_First = 0 or else Item.Formal_First > Info.Parameter_Count",
  "         or else Item.Count > Info.Parameter_Count - Item.Formal_First + 1)",
  "      then Globals := Invalid_State; return; end if;",
  "      Frame := Routine_Frame (Text, Globals, Info, Index, Header.Position);",
  "      if Frame.Position = 0 then Globals := Invalid_State; return; end if;",
  ""
].flatMap expectedTokens

def contextTokens : List String := [
  "      declare",
  "         In_Action : constant Boolean := Index <= Info.Protected_Routine_Count;",
  "         Allows_Effects : constant Boolean := Item.Kind = Packages.Procedure_Routine and then not In_Action;",
  "         Catalog : constant Function_Catalog := Package_Catalog (Frame, Info, Item, In_Action);",
  "      begin",
  ""
].flatMap expectedTokens

def choiceTokens : List String := [
  "         if Item.Kind = Packages.Function_Routine and then",
  "           Take_Token (Text, Frame.Position, Left_Parenthesis) /= 0",
  "         then",
  ""
].flatMap expectedTokens

def expressionTokens : List String := [
  "            if In_Action then Globals := Invalid_State; return; end if;",
  "            declare",
  "               Context : constant Body_Context := (Context_Of ((Frame, False, False)) with delta Declaration_Count => 0);",
  "               Value : constant Input_Result := Expression_Body",
  "                 (Text, Context, Frame.Position, (0, Item.Result_Kind, Item.Result_Bounds, 0), Catalog);",
  "            begin",
  "               if Value.After <= Original then Globals := Invalid_State; return; end if;",
  "               Following := Value.After;",
  "               Item.May_Read := Value.Reads.State_Reads;",
  "               Item.Direct_Callees := Value.Reads.Direct_Callees;",
  "               Item.May_Write := Packages.Empty_State_Set;",
  "               Item.Assigned := False;",
  "            end;",
  ""
].flatMap expectedTokens

def localTokens : List String := [
  "            while Take_Token (Text, Frame.Position, Begin_Keyword) = 0 loop",
  "               pragma Loop_Invariant (Valid_State (Text, Frame) and then Frame.Position > 0);",
  "               pragma Loop_Variant (Increases => Frame.Position);",
  "               Before := Frame.Position;",
  "               First := Skip_At (Text, Frame.Position);",
  "               Last := Name_After (Text, First);",
  "               if Item.Count > 0 and then",
  "                 (for some I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 =>",
  "                   Packages.Same_Name (Text, (First, Last), Info.Parameters (I).Body_Name))",
  "               then Globals := Invalid_State; return; end if;",
  "               Object := Package_Object_At (Text, Frame, Info, Local => True, Catalog => Catalog);",
  "               if Object.Frame.Position <= Before then Globals := Invalid_State; return; end if;",
  "               Reads := Packages.Union (Reads, Object.Reads);",
  "               Frame := Object.Frame;",
  "            end loop;",
  ""
].flatMap expectedTokens

def beginTokens : List String := [
  "            Frame.Position := Take_Token (Text, Frame.Position, Begin_Keyword);",
  ""
].flatMap expectedTokens

def outputTokens : List String := [
  "            if Item.Count > 0 then",
  "               for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop",
  "                  pragma Loop_Invariant (Valid_State (Text, Frame) and then Frame.Position > 0);",
  "                  Formal := Info.Parameters (I);",
  "                  if Formal.Mode = Procedures.Output then",
  "                     if not Packages.Valid_Name (Text, Formal.Body_Name) then Globals := Invalid_State; return; end if;",
  "                     First := Skip_At (Text, Frame.Position);",
  "                     Last := Name_After (Text, First);",
  "                     if not Packages.Same_Name (Text, (First, Last), Formal.Body_Name) then",
  "                        Globals := Invalid_State; return;",
  "                     end if;",
  "                     Value_First := Take_Token (Text, Last, Assignment);",
  "                     declare Context : constant Body_Context :=",
  "                       (Context_Of ((Frame, False, False)) with delta Declaration_Count => 0);",
  "                     begin",
  "                        declare",
  "                           Getter : constant Scalar_Expressions.Expression_Result := Read_User_Call",
  "                             (Text, Context, Value_First, Initial_Flow (Context), Catalog, Formal.Kind,",
  "                              Ordinary_Input, Array_Bindings.Empty_Values, Protected_Getter => True);",
  "                        begin",
  "                           if Getter.After /= 0 then",
  "                              if Formal.Kind = Functions.Integer_Kind and then",
  "                                (Scalars.Is_Empty (Getter.Bounds) or else not Included (Getter.Bounds, Formal.Bounds))",
  "                              then Globals := Invalid_State; return; end if;",
  "                              Value_After := Getter.After;",
  "                              Prefix_Acquires := True;",
  "                              Reads := Packages.Union (Reads, Getter.Reads.State_Reads);",
  "                              Prefix_Callees := Packages.Union_Callees (Prefix_Callees, Getter.Reads.Direct_Callees);",
  "                           else",
  "                              declare Value : constant Input_Result := Read_Function_Input",
  "                                (Text, Context, Value_First, Initial_Flow (Context), Catalog,",
  "                                 (Formal.Body_Name.First, Formal.Body_Name.After, Formal.Kind, Formal.Bounds, 0),",
  "                                 Ordinary_Input, Array_Bindings.Empty_Values);",
  "                              begin",
  "                                 Value_After := Value.After;",
  "                                 Reads := Packages.Union (Reads, Value.Reads.State_Reads);",
  "                                 Prefix_Callees := Packages.Union_Callees (Prefix_Callees, Value.Reads.Direct_Callees);",
  "                              end;",
  "                           end if;",
  "                        end;",
  "                     end;",
  "                     Following := Take_Token (Text, Value_After, Semicolon);",
  "                     if Following <= Frame.Position then Globals := Invalid_State; return; end if;",
  "                     Frame.Position := Following;",
  "                     Initialized := True;",
  "                  end if;",
  "               end loop;",
  "               --  All prefix RHSs use the same frame without any output formal.",
  "               --  Only the completed prefix introduces the writable outputs.",
  "               for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop",
  "                  Formal := Info.Parameters (I);",
  "                  if Formal.Mode = Procedures.Output then",
  "                     if not Packages.Valid_Name (Text, Formal.Body_Name) then Globals := Invalid_State; return; end if;",
  "                     Mark := (Formal.Body_Type_Name, Formal.Body_Type_Name.After,",
  "                       Formal.Kind, Formal.Bounds, Formal.Type_Identity);",
  "                     Append_Package_Formal (Frame, Formal.Body_Name, Mark, Formal.Mode);",
  "                     if Frame.Position = 0 then Globals := Invalid_State; return; end if;",
  "                  end if;",
  "               end loop;",
  "            end if;",
  ""
].flatMap expectedTokens

def validTokens : List String := [
  "            if not Valid_State (Text, Frame) then Globals := Invalid_State; return; end if;",
  ""
].flatMap expectedTokens

def statementTokens : List String := [
  "            declare",
  "               Context : constant Body_Context :=",
  "                 (Context_Of ((Frame, Initialized, False), Procedure_Effects => Allows_Effects)",
  "                    with delta Declaration_Count => 0);",
  "               Input : Application_Scan := Application_Of (Body_Of",
  "                 ((Frame, Initialized, False), Procedure_Effects => Allows_Effects));",
  "               Input_Count : constant Scalar_Expressions.Binding_Count := Input.Count;",
  "               Result : Application_Scan (Input_Count);",
  "            begin",
  "               Input.Allow_Procedure_Calls := Allows_Effects;",
  "               Input.Acquires_Protected := Prefix_Acquires;",
  "               Input.Scan.Reads.State_Reads := Reads;",
  "               Input.Scan.Reads.Direct_Callees := Packages.Union_Callees (Frame.Direct_Callees, Prefix_Callees);",
  "               Result := Application_Tail (Text, Context, Input,",
  "                 (if Item.Kind = Packages.Function_Routine then Return_Only else End_Only),",
  "                 Item.Kind = Packages.Procedure_Routine and then not Initialized,",
  "                 Catalog, Procedures.Empty_Metadata);",
  "               if Result.Scan.Position = 0 then Globals := Invalid_State; return; end if;",
  "               if Item.Kind = Packages.Function_Routine then",
  "                  declare Value : constant Input_Result := Function_Return (Text, Context, Result.Scan,",
  "                    (0, Item.Result_Kind, Item.Result_Bounds, 0), Catalog);",
  "                  begin",
  "                     Value_After := Value.After;",
  "                     Result.Scan.Reads := Scalar_Expressions.Union_Reads (Result.Scan.Reads, Value.Reads);",
  "                  end;",
  "                  Result.Scan.Position := Take_Token (Text, Value_After, Semicolon);",
  "                  if Result.Scan.Position = 0 or else Result.Scan.Writes /= Packages.Empty_State_Set then",
  "                     Globals := Invalid_State; return;",
  "                  end if;",
  "               end if;",
  "               First := Skip_At (Text, Take_Token (Text, Result.Scan.Position, End_Keyword));",
  "               Last := Name_After (Text, First);",
  "               Following := Take_Token (Text, Last, Semicolon);",
  "               if Following <= Original or else not Packages.Same_Name (Text, (First, Last), Item.Body_Name) then",
  "                  Globals := Invalid_State; return;",
  "               end if;",
  "               if Item.Kind = Packages.Procedure_Routine then",
  "                  Item.Effects := (if In_Action then Procedures.No_Effects",
  "                                   else Completed_Effects (Result.Scan));",
  "                  Info.Direct_Uses := Names.Union (Info.Direct_Uses, Item.Effects.Direct_Uses);",
  "               end if;",
  "               Item.May_Read := Result.Scan.Reads.State_Reads;",
  "               Item.Direct_Callees := Result.Scan.Reads.Direct_Callees;",
  "               Item.May_Write := Result.Scan.Writes;",
  "               Item.Assigned := Result.Scan.Assigned;",
  "               Item.Acquires_Protected := Result.Acquires_Protected;",
  "            end;",
  ""
].flatMap expectedTokens

def footerTokens : List String := [
  "         Item.Body_After := Following;",
  "         Info.Routines (Index) := Item;",
  "         Info.Completed := Index;",
  "         Info.Assigned := Info.Assigned or Item.Assigned;",
  "         Globals.Position := Following;",
  "      end;",
  "   end Package_Completion_At;"
].flatMap expectedTokens

/-- Each stage consumes the original source interval interpreted by the
matching constructor of Completion.Tree. The native declarations retain both
prefix accumulators, the action context, and all partial-failure writes. -/
def render : Completion.Tree → List String
  | .locals next => localTokens ++ render next
  | .beginBody next => beginTokens ++ render next
  | .outputs next => outputTokens ++ render next
  | .valid next => validTokens ++ render next
  | .statements => statementTokens

def bodyTokens : List String := prefixTokens ++ contextTokens ++ choiceTokens ++ expressionTokens ++
  ["else"] ++ render tree ++ expectedTokens "end if;" ++ footerTokens

structure Checked (tokens : List String) : Prop where
  header : SourceBridge.procedureHeader "package_completion_at" "is" tokens =
    some ApplicationPackageBodies.SourceChecks.completionHeader
  body : ApplicationPackageBodies.SourceChecks.ordinaryProcedure "package_completion_at" tokens = some bodyTokens

end Silver.Packages.ProtectedObjects.Completion.Native
