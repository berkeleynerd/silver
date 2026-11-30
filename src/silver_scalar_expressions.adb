with Silver_Scalar_Literals;

package body Silver_Scalar_Expressions with SPARK_Mode => On is
   package Scalars renames Silver_Scalars;
   package Array_Bindings renames Silver_Array_Bindings;
   use type Scalars.Wide;
   use type Silver_Scalar_Literals.Literal_Value;

   function Body_Environment (Names : Environment) return Environment is
     (Count => Names.Count,
      Items => (for Index in Binding_Index => Body_Binding (Names.Items (Index))));

   function Lookup_Model
     (Text : String; Names : Environment; First, After : Literal_Position;
      Index : Binding_Count;
      Qualifier_First : Literal_Position := 0;
      Qualifier_After : Literal_Position := 0) return Binding_Count is
     (if First = 0 or else After <= First or else Index = 0 then 0
      elsif Equal_Name (Text, Names.Items (Index).First, Names.Items (Index).After,
                        First, After)
        and then (if Qualifier_First = 0 then Names.Items (Index).Qualifier_First = 0
          else Names.Items (Index).Qualifier_First > 0
            and then Equal_Name (Text, Names.Items (Index).Qualifier_First,
              Names.Items (Index).Qualifier_After, Qualifier_First, Qualifier_After))
      then Index else Lookup_Model
        (Text, Names, First, After, Index - 1, Qualifier_First, Qualifier_After));

   function Lookup
     (Text : String; Names : Environment; First, After : Literal_Position;
      Qualifier_First : Literal_Position := 0;
      Qualifier_After : Literal_Position := 0)
      return Binding_Count is
      Index : Binding_Count := Names.Count;
   begin
      if First = 0 or else After <= First then return 0; end if;
      while Index > 0 loop
         pragma Loop_Invariant (Index <= Names.Count);
         pragma Loop_Invariant (Static =>
           Lookup_Model (Text, Names, First, After, Names.Count, Qualifier_First, Qualifier_After)
             = Lookup_Model (Text, Names, First, After, Index, Qualifier_First, Qualifier_After));
         pragma Loop_Variant (Decreases => Index);
         if Equal_Name (Text, Names.Items (Index).First, Names.Items (Index).After,
                        First, After)
           and then (if Qualifier_First = 0 then Names.Items (Index).Qualifier_First = 0
             else Names.Items (Index).Qualifier_First > 0
               and then Equal_Name (Text, Names.Items (Index).Qualifier_First,
                 Names.Items (Index).Qualifier_After, Qualifier_First, Qualifier_After))
         then return Index; end if;
         Index := Index - 1;
      end loop;
      return 0;
   end Lookup;

   function Skip (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Runtime => (if Position = 0 then Skip'Result = 0
                else Skip'Result in Position .. Text'Last + 1),
         Static => Skip'Result =
           (if Position = 0 then 0 else Trivia_End (Text, Position)));
   function Skip (Text : String; Position : Literal_Position) return Literal_Position is
      Next : Cursor;
   begin
      if Position = 0 then return 0; end if;
      Next := Position;
      Skip_Trivia (Text, Next);
      return Next;
   end Skip;

   function Symbol (Text : String; Position : Literal_Position; Item : Character)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => Symbol'Result = 0
         or else Symbol'Result in Position + 1 .. Text'Last + 1;
   function Symbol (Text : String; Position : Literal_Position; Item : Character)
      return Literal_Position is
     (declare First : constant Literal_Position := Skip (Text, Position);
      begin (if First = 0 or else First > Text'Last or else Text (First) /= Item
             then 0 else First + 1));

   function Name_After (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Runtime => Name_After'Result = 0
         or else Name_After'Result in Position + 1 .. Text'Last + 1,
         Static => Name_After'Result =
           (if Position = 0 then 0 else Identifier_End (Text, Position)));
   function Name_After (Text : String; Position : Literal_Position) return Literal_Position is
      Next : Cursor;
      Matched : Boolean;
   begin
      if Position = 0 then return 0; end if;
      Next := Position;
      Match_Identifier (Text, Next, Matched);
      return (if Matched then Next else 0);
   end Name_After;

   function Read_Reference (Text : String; Position : Literal_Position)
      return Name_Reference is
     (declare First : constant Literal_Position := Skip (Text, Position);
              After : constant Literal_Position := Name_After (Text, First);
              Dot_First : constant Literal_Position := Skip (Text, After);
      begin
        (if First = 0 or else After <= First then Invalid_Reference
         elsif Dot_First > 0 and then Dot_First <= Text'Last and then Text (Dot_First) = '.'
           and then (Dot_First = Text'Last or else Text (Dot_First + 1) /= '.') then
           (declare Member_First : constant Literal_Position := Skip (Text, Dot_First + 1);
                    Member_After : constant Literal_Position := Name_After (Text, Member_First);
            begin
              (if Member_First = 0 or else Member_After <= Member_First
               then Invalid_Reference else (Member_First, Member_After, First, After)))
         else (First, After, 0, 0)));

   function Private_State_Of
     (Info : Packages.Metadata; Object : Watched_Object) return Packages.State_Id is
   begin
      if Object.Present then
         for State in 1 .. Info.State_Count loop
            if State_Matches (Info.States (State), Object) then return State; end if;
            pragma Loop_Invariant (Static =>
              (for all Earlier in 1 .. State => not State_Matches (Info.States (Earlier), Object)));
         end loop;
      end if;
      return 0;
   end Private_State_Of;

   function Object_Read
     (Info : Packages.Metadata; Watch : Watched_Object; Definition : Packages.Name_Span;
      Kind : Functions.Scalar_Kind; Qualified : Boolean) return Read_Effect is
      Object : constant Watched_Object := (True, Definition, Kind);
      Result : Read_Effect := No_Reads;
   begin
      if Qualified then return Result; end if;
      Result.Watched_Object := Watch = Object;
      declare State : constant Packages.State_Id := Private_State_Of (Info, Object);
      begin
         if State /= 0 then Result.State_Reads (State) := True; end if;
      end;
      return Result;
   end Object_Read;

   function Read_Array_Attribute
     (Text : String; Position : Literal_Position; Names : Environment;
      Arrays : Silver_Array_Bindings.Metadata;
      Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0;
      Range_Query : Boolean := False) return Expression_Result is
      First : constant Literal_Position := Skip (Text, Position);
      After : constant Literal_Position := Name_After (Text, First);
      Attribute_First : constant Literal_Position := Skip
        (Text, Symbol (Text, After, Character'Val (39)));
      Attribute_After : constant Literal_Position := Name_After (Text, Attribute_First);
      Target : constant Array_Bindings.Binding_Count := Array_Bindings.Lookup
        (Text, Arrays, First, After);
      Type_Id : constant Array_Bindings.Type_Count := Array_Bindings.Lookup_Type
        (Text, Arrays.Types, First, After);
      Bounds : Scalars.Interval;
   begin
      if First = 0 or else After <= First or else Attribute_First = 0
        or else Attribute_After <= Attribute_First
        or else Lookup (Text, Names, First, After) /= 0
        or else (Mask_First /= 0
          and then Equal_Name (Text, Mask_First, Mask_After, First, After))
      then return Invalid; end if;
      if Target /= 0 then
         if Arrays.Items (Target).Boolean_Elements then return Invalid; end if;
         Bounds := Arrays.Items (Target).Bounds;
      elsif Type_Id /= 0 then
         Bounds := Arrays.Types.Items (Type_Id).Bounds;
      else return Invalid;
      end if;
      if Range_Query then
         if not Name_Is (Text, Attribute_First, Attribute_After, "range")
         then return Invalid; end if;
      elsif Name_Is (Text, Attribute_First, Attribute_After, "first") then
         Bounds := Scalars.Singleton (Bounds.Lower);
      elsif Name_Is (Text, Attribute_First, Attribute_After, "last") then
         Bounds := Scalars.Singleton (Bounds.Upper);
      elsif Name_Is (Text, Attribute_First, Attribute_After, "length") then
         Bounds := Scalars.Singleton (Scalars.Value
           ((Scalars.Wide (Bounds.Upper) - Scalars.Wide (Bounds.Lower)) + 1));
      else return Invalid;
      end if;
      return (Attribute_After, Bounds, 1, True, No_Reads);
   end Read_Array_Attribute;

   function Literal_Result
     (Number : Silver_Scalar_Literals.Literal_Result; Negative : Boolean)
      return Expression_Result is
     (declare Checked : constant Scalars.Check_Result := Scalars.Checked
        ((if Negative then -Number.Value else Number.Value),
         (if Negative then -Number.Value else Number.Value));
      begin (if Number.After = 0 or else not Checked.Safe then Invalid
             else (Number.After, Checked.Bounds, 1, True, No_Reads)));

   function Unary_Result (Operand : Expression_Result; Operator : Character)
      return Expression_Result is
     (declare Checked : constant Scalars.Check_Result :=
        (case Operator is
           when '+' => (True, Operand.Bounds),
           when '-' => Scalars.Negate (Operand.Bounds),
           when 'a' => Scalars.Absolute (Operand.Bounds),
           when others => Scalars.Invalid);
      begin (if Operand.After = 0 or else not Checked.Safe then Invalid
             else (Operand with delta Bounds => Checked.Bounds)));

   function Binary_Result
     (Left, Right : Expression_Result; Operator : Character) return Expression_Result is
     (declare Checked : constant Scalars.Check_Result :=
        (case Operator is
           when '+' => Scalars.Add (Left.Bounds, Right.Bounds),
           when '-' => Scalars.Subtract (Left.Bounds, Right.Bounds),
           when '*' => Scalars.Multiply (Left.Bounds, Right.Bounds),
           when '/' => Scalars.Divide (Left.Bounds, Right.Bounds),
           when 'm' => Scalars.Modulo (Left.Bounds, Right.Bounds),
           when 'r' => Scalars.Remainder (Left.Bounds, Right.Bounds),
           when others => Scalars.Invalid);
      begin (if Left.After = 0 or else Right.After = 0 or else not Checked.Safe
               or else Left.Operands > Max_Operands - Right.Operands
             then Invalid else (Right.After, Checked.Bounds, Left.Operands + Right.Operands,
                                Left.Static and then Right.Static, Union_Reads (Left.Reads, Right.Reads))));

   function Close_Result (Text : String; Value : Expression_Result) return Expression_Result is
     (declare After : constant Literal_Position := Symbol (Text, Value.After, ')');
      begin (if After = 0 then Invalid else (Value with delta After => After)));

   function Openings_Model (Text : String; Current : Opening_Run) return Opening_Run is
     (declare After : constant Literal_Position := Symbol (Text, Current.Position, Character'Val (40));
      begin (if After = 0 then Current
             else Openings_Model (Text, (After, Current.Additional + 1))));

   function Read_Openings (Text : String; Position : Cursor) return Opening_Run is
      Current : Opening_Run := (Position, 0);
      Expected : constant Opening_Run := Openings_Model (Text, Current) with Ghost => Static;
   begin
      loop
         pragma Loop_Invariant (Current.Position in Position .. Text'Last + 1
           and then Current.Additional <= Current.Position - Position);
         pragma Loop_Invariant (Static => Expected = Openings_Model (Text, Current));
         pragma Loop_Variant (Increases => Current.Position);
         declare After : constant Literal_Position := Symbol (Text, Current.Position, Character'Val (40));
         begin
            pragma Assert (Static => Expected =
              (if After = 0 then Current else Openings_Model (Text, (After, Current.Additional + 1))));
            if After = 0 then return Current; end if;
            Current := (After, Current.Additional + 1);
         end;
      end loop;
   end Read_Openings;

end Silver_Scalar_Expressions;
