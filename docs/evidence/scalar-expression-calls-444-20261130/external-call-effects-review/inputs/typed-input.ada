   type Input_Policy is record
      Mask : Packages.Name_Span;
      Array_Reads : Scalar_Expressions.Array_Read_Mode;
      Watch : Watched_Object;
   end record;
   Ordinary_Input : constant Input_Policy :=
     (Packages.No_Name, Scalar_Expressions.All_Elements, No_Watched_Object);
   type Input_Result is record
      After : Literal_Position;
      Reads : Scalar_Expressions.Read_Effect;
   end record;
   Invalid_Input : constant Input_Result := (0, Scalar_Expressions.No_Reads);

   function Read_Function_Input
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Parameter : Functions.Formal; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array) return Input_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After),
       Post => (if Read_Function_Input'Result.After = 0 then Read_Function_Input'Result = Invalid_Input
         else Read_Function_Input'Result.After in Position + 1 .. Text'Last + 1),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 74);
   function Read_Function_Input
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Parameter : Functions.Formal; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array) return Input_Result is
   begin
      if Position = 0 then return Invalid_Input;
      elsif Parameter.Type_Id /= 0 then
         declare
            First : constant Literal_Position := Skip_At (Text, Position);
            After : constant Literal_Position := Name_After (Text, First);
            Name : constant Packages.Name_Span := (First, After);
         begin
            if Packages.Same_Name (Text, Name, Policy.Mask) or else Packages.Same_Name
              (Text, Name, (Context.Mask_First, Context.Mask_After)) then return Invalid_Input; end if;
            return (Array_Actual_After (Text, Context, Position, Parameter.Type_Id), Scalar_Expressions.No_Reads);
         end;
      elsif Parameter.Kind = Functions.Boolean_Kind then
         declare Condition : Condition_Result (Facts.Count);
         begin
            Read_Condition_Into (Text, Context, Position, Facts, Condition, Initials, Catalog, Policy);
            return (if Condition.After = 0 then Invalid_Input else (Condition.After, Condition.Reads));
         end;
      else
         declare Value : constant Scalar_Expressions.Expression_Result := Read_Integer_Expression
           (Text, Position, Context.Scalar_Names, Policy.Mask.First, Policy.Mask.After,
            Arrays => Context.Array_Names, Initials => Initials, Elaborating => Context.Elaborating,
            Array_Reads => Policy.Array_Reads, Facts => Facts, Declaration_Count => Context.Declaration_Count,
            Exec_Context => Context, Catalog => Catalog, Watch => Policy.Watch);
         begin
            return (if Value.After = 0 or else Scalars.Is_Empty (Value.Bounds)
              or else not Included (Value.Bounds, Parameter.Bounds) then Invalid_Input else (Value.After, Value.Reads));
         end;
      end if;
   end Read_Function_Input;

   type Function_Input_Set is array (Functions.Formal_Index) of Boolean with Pack;
   type Input_Step is record
      After : Literal_Position;
      Selected : Functions.Formal_Count;
      Named : Boolean;
      Reads : Scalar_Expressions.Read_Effect;
   end record;
   Invalid_Input_Step : constant Input_Step := (0, 0, False, Scalar_Expressions.No_Reads);
   function Read_Input_Step
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array; First, Last, Ordinal : Functions.Formal_Index;
      Named : Boolean; Seen : Function_Input_Set) return Input_Step
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Function_Head (Catalog, Head)
         and then First <= Ordinal and then Ordinal <= Last and then Last <= Input_Limit (Catalog, Head),
       Post => (if Read_Input_Step'Result.After = 0 then Read_Input_Step'Result = Invalid_Input_Step
         else Read_Input_Step'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Input_Step'Result.Selected in First .. Last
           and then not Seen (Read_Input_Step'Result.Selected)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 75);
   function Read_Input_Step
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array; First, Last, Ordinal : Functions.Formal_Index;
      Named : Boolean; Seen : Function_Input_Set) return Input_Step is
      Association : constant Actual_Association :=
        Input_Association (Text, Position, Catalog, Head, First, Last, Ordinal, Named);
   begin
      if Association.Formal = 0 or else Seen (Association.Formal) then return Invalid_Input_Step; end if;
      declare
         Value : constant Input_Result := Read_Function_Input
           (Text, Context, Association.Payload_First, Facts, Catalog,
            Function_Input (Catalog, Head, Association.Formal), Policy, Initials);
         After : constant Literal_Position := Take_Token
           (Text, Value.After, (if Ordinal = Last then Right_Parenthesis else Comma));
      begin
         return (if After = 0 then Invalid_Input_Step else (After, Association.Formal, Association.Named, Value.Reads));
      end;
   end Read_Input_Step;

   No_Function_Inputs : constant Function_Input_Set := (others => False);
   function Input_Tail_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array; First, Last, Ordinal : Functions.Formal_Index;
      Named : Boolean; Seen : Function_Input_Set; Reads : Scalar_Expressions.Read_Effect) return Input_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Function_Head (Catalog, Head)
         and then First <= Ordinal and then Ordinal <= Last and then Last <= Input_Limit (Catalog, Head),
       Post => (if Input_Tail_Model'Result.After = 0 then Input_Tail_Model'Result = Invalid_Input
         else Input_Tail_Model'Result.After in Position + 1 .. Text'Last + 1),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 76);
   function Input_Tail_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array; First, Last, Ordinal : Functions.Formal_Index;
      Named : Boolean; Seen : Function_Input_Set; Reads : Scalar_Expressions.Read_Effect) return Input_Result is
     (declare Step : constant Input_Step := Read_Input_Step
        (Text, Context, Position, Facts, Catalog, Head, Policy, Initials, First, Last, Ordinal, Named, Seen);
      begin (if Step.After = 0 then Invalid_Input else
        (declare Combined : constant Scalar_Expressions.Read_Effect := Scalar_Expressions.Union_Reads (Reads, Step.Reads);
         begin (if Ordinal = Last then (Step.After, Combined) else Input_Tail_Model
           (Text, Context, Step.After, Facts, Catalog, Head, Policy, Initials, First, Last, Ordinal + 1,
            Step.Named, (Seen with delta Step.Selected => True), Combined)))));

   function Read_Many_Inputs
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array; First, Last : Functions.Formal_Index) return Input_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Function_Head (Catalog, Head) and then First < Last
         and then Last <= Input_Limit (Catalog, Head),
       Post => (Runtime => (if Read_Many_Inputs'Result.After = 0 then Read_Many_Inputs'Result = Invalid_Input
         else Read_Many_Inputs'Result.After in Position + 1 .. Text'Last + 1),
         Static => Read_Many_Inputs'Result = Input_Tail_Model
           (Text, Context, Position, Facts, Catalog, Head, Policy, Initials,
            First, Last, First, False, No_Function_Inputs, Scalar_Expressions.No_Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 77);
   function Read_Many_Inputs
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array; First, Last : Functions.Formal_Index) return Input_Result is
      Cursor : Literal_Position := Position;
      Named : Boolean := False;
      Seen : Function_Input_Set := No_Function_Inputs;
      Reads : Scalar_Expressions.Read_Effect := Scalar_Expressions.No_Reads;
      Expected : constant Input_Result := Input_Tail_Model
        (Text, Context, Position, Facts, Catalog, Head, Policy, Initials,
         First, Last, First, Named, Seen, Reads) with Ghost => Static;
   begin
      for Ordinal in First .. Last loop
         pragma Loop_Invariant (Cursor in Position .. Text'Last + 1);
         pragma Loop_Invariant (Static => Expected = Input_Tail_Model
           (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials,
            First, Last, Ordinal, Named, Seen, Reads));
         declare
            Step : constant Input_Step := Read_Input_Step
              (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials, First, Last, Ordinal, Named, Seen);
            Tail : constant Input_Result := Input_Tail_Model
              (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials,
               First, Last, Ordinal, Named, Seen, Reads) with Ghost => Static;
         begin
            if Step.After = 0 then
               pragma Assert (Static => Expected = Tail and then Tail = Invalid_Input);
               return Invalid_Input;
            end if;
            Reads := Scalar_Expressions.Union_Reads (Reads, Step.Reads);
            if Ordinal = Last then
               pragma Assert (Static => Tail = (Step.After, Reads));
               return (Step.After, Reads);
            end if;
            Seen (Step.Selected) := True;
            Named := Step.Named;
            Cursor := Step.After;
            pragma Assert (Static => Tail = Input_Tail_Model
              (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials,
               First, Last, Ordinal + 1, Named, Seen, Reads));
         end;
      end loop;
      return Invalid_Input;
   end Read_Many_Inputs;

   function Call_Value
     (Text : String; Catalog : Function_Catalog; Head : Function_Head; Watch : Watched_Object;
      Input : Input_Result)
      return Scalar_Expressions.Expression_Result is
     (if Input.After = 0 then Scalar_Expressions.Invalid else
       (Input.After, Function_Signature (Catalog, Head).Result_Bounds, 1, False,
        (if Head.Origin = Library_Function then Scalar_Expressions.Union_Reads
           (Input.Reads, Callee_Reads (Text, Catalog.Library_Info, Watch,
              Catalog.Library_Info.Routines (Head.Library_Id).May_Read)) else Input.Reads)))
     with Global => null, Pre => Valid_Function_Head (Catalog, Head);

   function Read_User_Call
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Expected_Kind : Functions.Scalar_Kind; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After),
       Post => (if Read_User_Call'Result.After = 0 then Read_User_Call'Result = Scalar_Expressions.Invalid
         else Read_User_Call'Result.After in Position + 1 .. Text'Last + 1
           and then Read_User_Call'Result.Operands = 1 and then not Read_User_Call'Result.Static),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 11);
   function Read_User_Call
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Expected_Kind : Functions.Scalar_Kind; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array) return Scalar_Expressions.Expression_Result is
      Head : constant Function_Head := Resolve_Function (Text, Context, Catalog, Position, Policy.Mask);
   begin
      if Head.Origin = No_Function then return Scalar_Expressions.Invalid; end if;
      declare
         Item : constant Functions.Signature := Function_Signature (Catalog, Head);
         Limit : constant Functions.Formal_Count := Input_Limit (Catalog, Head);
         Start : constant Literal_Position := Take_Token (Text, Head.After, Left_Parenthesis);
         Last : Functions.Formal_Index;
      begin
         if Item.Result_Kind /= Expected_Kind or else Scalars.Is_Empty (Item.Result_Bounds) then
            return Scalar_Expressions.Invalid;
         elsif Head.Origin = Library_Function and then
           (Catalog.Library_Info.Routines (Head.Library_Id).May_Write /= Packages.Empty_State_Set
            or else not Packages.Within (Catalog.Library_Info.Routines (Head.Library_Id).May_Read,
                                         Catalog.Library_Info.State_Count)) then
            return Scalar_Expressions.Invalid;
         elsif Item.Count = 0 then
            return (if Start /= 0 then Scalar_Expressions.Invalid else
              Call_Value (Text, Catalog, Head, Policy.Watch, (Head.After, Scalar_Expressions.No_Reads)));
         elsif Start <= Position or else Item.Formal_First = 0 or else Item.Formal_First > Limit
           or else Item.Count > Limit - Item.Formal_First + 1
           or else not Group_Contains (Text, Start, Matching_Close)
         then return Scalar_Expressions.Invalid; end if;
         Last := Item.Formal_First + Item.Count - 1;
         if Head.Origin = Library_Function and then not Library_Inputs_Valid (Catalog, Item.Formal_First, Last)
         then return Scalar_Expressions.Invalid; end if;
         if Item.Count = 1 then
            declare Step : constant Input_Step := Read_Input_Step
              (Text, Context, Start, Facts, Catalog, Head, Policy, Initials,
               Last, Last, Last, False, No_Function_Inputs);
            begin return Call_Value (Text, Catalog, Head, Policy.Watch, (Step.After, Step.Reads)); end;
         end if;
         return Call_Value (Text, Catalog, Head, Policy.Watch, Read_Many_Inputs
           (Text, Context, Start, Facts, Catalog, Head, Policy, Initials, Item.Formal_First, Last));
      end;
   end Read_User_Call;
