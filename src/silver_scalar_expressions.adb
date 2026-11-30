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
      return (Attribute_After, Bounds, 1, True);
   end Read_Array_Attribute;

   function Literal_Result
     (Number : Silver_Scalar_Literals.Literal_Result; Negative : Boolean)
      return Expression_Result
     with Post => Literal_Result'Result.After = 0
       or else (Literal_Result'Result.After = Number.After
         and then Literal_Result'Result.Operands = 1);
   function Literal_Result
     (Number : Silver_Scalar_Literals.Literal_Result; Negative : Boolean)
      return Expression_Result is
     (declare Checked : constant Scalars.Check_Result := Scalars.Checked
        ((if Negative then -Number.Value else Number.Value),
         (if Negative then -Number.Value else Number.Value));
      begin (if Number.After = 0 or else not Checked.Safe then Invalid
             else (Number.After, Checked.Bounds, 1, True)));

   function Unary_Result (Operand : Expression_Result; Operator : Character)
      return Expression_Result
     with Post => Unary_Result'Result.After = 0
       or else (Unary_Result'Result.After = Operand.After
         and then Unary_Result'Result.Operands = Operand.Operands);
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
     (Left, Right : Expression_Result; Operator : Character) return Expression_Result
     with Post => Binary_Result'Result.After = 0
       or else (Binary_Result'Result.After = Right.After
         and then Binary_Result'Result.Operands >= Left.Operands
         and then Binary_Result'Result.Operands >= Right.Operands);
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
                                Left.Static and then Right.Static)));

   function Close_Result (Text : String; Value : Expression_Result) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1,
       Post => Close_Result'Result.After = 0
         or else (Close_Result'Result.After in Value.After + 1 .. Text'Last + 1
           and then Close_Result'Result.Operands = Value.Operands);
   function Close_Result (Text : String; Value : Expression_Result) return Expression_Result is
     (declare After : constant Literal_Position := Symbol (Text, Value.After, ')');
      begin (if After = 0 then Invalid else (Value with delta After => After)));

   function Read_Array_Atom
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position;
      Target : Array_Bindings.Binding_Index; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean)
      return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays)
         and then Target <= Arrays.Count,
       Post => Read_Array_Atom'Result.After = 0
         or else (Read_Array_Atom'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Array_Atom'Result.Operands > 0),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 0);
   function Read_Array_Atom
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position;
      Target : Array_Bindings.Binding_Index; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean)
      return Expression_Result is
     (declare Open_After : constant Literal_Position := Symbol (Text, Position, Character'Val (40));
      begin
        (if Open_After = 0 or else Arrays.Items (Target).Boolean_Elements then Invalid
         else
           (declare Subscript : constant Expression_Result := Read_Expression
              (Text, Open_After, Names, Mask_First, Mask_After,
               Arrays => Arrays, Array_Reads => No_Elements);
                    Close_After : constant Literal_Position := Symbol (Text, Subscript.After, ')');
            begin
              (if Close_After <= Position
                 or else Subscript.Operands = Max_Operands
                 or else not Array_Bindings.Contains (Arrays.Items (Target), Subscript.Bounds)
               then Invalid
               else (Close_After,
                 Array_Bindings.Read_Bounds (Arrays, Initials, Elaborating, Target, Subscript.Bounds),
                 Subscript.Operands + 1, False)))));

   function Read_Atom
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position;
      Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode)
      return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Read_Atom'Result.After = 0
         or else (Read_Atom'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Atom'Result.Operands > 0),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 0);
   function Read_Atom
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position;
      Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode)
      return Expression_Result is
     (declare First : constant Literal_Position := Skip (Text, Position);
              Reference : constant Name_Reference := Read_Reference (Text, First);
              After : constant Literal_Position := Reference.After;
              Index : constant Binding_Count := Lookup
                (Text, Names, Reference.First, After,
                 Reference.Qualifier_First, Reference.Qualifier_After);
              Target : constant Array_Bindings.Binding_Count :=
                (if Reference.Qualifier_First = 0 then
                   Array_Bindings.Lookup (Text, Arrays, Reference.First, After) else 0);
      begin
        (if First = 0 or else First > Text'Last then Invalid
         else
           (declare Number : constant Silver_Scalar_Literals.Literal_Result :=
              Silver_Scalar_Literals.Read_Integer (Text, First);
            begin
              (if Number.After /= 0 then Literal_Result (Number, False)
               elsif After = 0 then Invalid
               elsif Mask_First /= 0
                 and then (if Reference.Qualifier_First = 0 then
                   Equal_Name (Text, Mask_First, Mask_After, Reference.First, After)
                   else Equal_Name (Text, Mask_First, Mask_After,
                     Reference.Qualifier_First, Reference.Qualifier_After))
               then Invalid
               --  A scoped scalar index hides an outer array of the same spelling.
               elsif Index /= 0 then
                 (After, Scalars.Normalize (Names.Items (Index).Bounds), 1, Names.Items (Index).Static)
               elsif Reference.Qualifier_First /= 0 then Invalid
               elsif Symbol (Text, After, Character'Val (39)) /= 0 then
                 Read_Array_Attribute (Text, Position, Names, Arrays, Mask_First, Mask_After)
               elsif Target = 0 or else Array_Reads = No_Elements
                 or else (Array_Reads = Mutable_Elements and then not Arrays.Items (Target).Mutable)
               then Invalid
               else Read_Array_Atom
                 (Text, After, Names, Mask_First, Mask_After, Target, Arrays, Initials, Elaborating)))));

   --  Consecutive openings cost source bytes but no operators. Keep their
   --  count in one frame, including when some enclosing groups have tails.
   type Opening_Run is record
      Position : Cursor;
      Additional : Natural range 0 .. Max_Source_Length;
   end record;

   function Openings_Model (Text : String; Current : Opening_Run) return Opening_Run
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Current.Position <= Text'Last + 1 and then Current.Additional < Current.Position,
       Post => Openings_Model'Result.Position in Current.Position .. Text'Last + 1
         and then Openings_Model'Result.Additional in Current.Additional ..
           Current.Additional + (Openings_Model'Result.Position - Current.Position),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Current.Position);
   function Openings_Model (Text : String; Current : Opening_Run) return Opening_Run is
     (declare After : constant Literal_Position := Symbol (Text, Current.Position, Character'Val (40));
      begin (if After = 0 then Current
             else Openings_Model (Text, (After, Current.Additional + 1))));

   function Read_Openings (Text : String; Position : Cursor) return Opening_Run
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Runtime => Read_Openings'Result.Position in Position .. Text'Last + 1
           and then Read_Openings'Result.Additional <= Read_Openings'Result.Position - Position,
         Static => Read_Openings'Result = Openings_Model (Text, (Position, 0)));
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

   function Read_Group
     (Text : String; Position : Cursor; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Read_Group'Result.After = 0
         or else (Read_Group'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Group'Result.Operands > 0),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 6);

   function Read_Primary
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Read_Primary'Result.After = 0
         or else (Read_Primary'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Primary'Result.Operands > 0),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 1);
   function Read_Primary
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
     (declare Open_After : constant Literal_Position := Symbol (Text, Position, Character'Val (40));
      begin
        (if Open_After = 0 then
           Read_Atom (Text, Position, Names, Mask_First, Mask_After,
                      Arrays, Initials, Elaborating, Array_Reads)
         else Read_Group (Text, Open_After, Names, Mask_First, Mask_After,
                          Arrays, Initials, Elaborating, Array_Reads)));

   function Read_Factor
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Read_Factor'Result.After = 0
         or else (Read_Factor'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Factor'Result.Operands > 0),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 2);
   function Read_Factor
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
     (declare First : constant Literal_Position := Skip (Text, Position);
              After : constant Literal_Position := Name_After (Text, First);
      begin
        (if First /= 0 and then After > First and then Name_Is (Text, First, After, "abs") then
           Unary_Result (Read_Primary (Text, After, Names, Mask_First, Mask_After,
                                       Arrays, Initials, Elaborating, Array_Reads), 'a')
         else Read_Primary (Text, Position, Names, Mask_First, Mask_After,
                            Arrays, Initials, Elaborating, Array_Reads)));

   type Precedence is (Adding, Multiplying);

   function Binary_After
     (Text : String; Position : Literal_Position; Level : Precedence) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => Binary_After'Result = 0
         or else (Position > 0 and then Binary_After'Result in Position + 1 .. Text'Last + 1);
   function Binary_After
     (Text : String; Position : Literal_Position; Level : Precedence) return Literal_Position is
     (if Position = 0 or else Position > Text'Last then 0
      elsif Level = Adding then (if Text (Position) in '+' | '-' then Position + 1 else 0)
      elsif Text (Position) = '*' then
        (if Position < Text'Last and then Text (Position + 1) = '*' then 0 else Position + 1)
      elsif Text (Position) = '/' then
        (if Position < Text'Last and then Text (Position + 1) = '=' then 0 else Position + 1)
      else
        (declare After : constant Literal_Position := Name_After (Text, Position);
         begin (if After /= 0 and then
           (Name_Is (Text, Position, After, "mod") or else Name_Is (Text, Position, After, "rem"))
         then After else 0)));

   function Read_Term
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Read_Term'Result.After = 0
         or else (Read_Term'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Term'Result.Operands > 0),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 3);

   --  Both levels use one left fold. A delimiter returns the accumulator at
   --  its existing cursor. A consumed operator must yield a later valid RHS.
   function Fold_Step
     (Text : String; Value : Expression_Result; Level : Precedence; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Fold_Step'Result.After = 0 or else Fold_Step'Result = Value
         or else (Fold_Step'Result.After in Value.After + 1 .. Text'Last + 1
           and then Fold_Step'Result.Operands >= Value.Operands),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 1);
   function Fold_Step
     (Text : String; Value : Expression_Result; Level : Precedence; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
     (declare Operator : constant Literal_Position := Skip (Text, Value.After);
              After : constant Literal_Position := Binary_After (Text, Operator, Level);
      begin
        (if Value.After = 0 then Invalid
         elsif After = 0 then Value
         else Binary_Result
           (Value,
            (if Level = Multiplying then Read_Factor
               (Text, After, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads)
             else Read_Term
               (Text, After, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads)),
            Lowercase (Text (Operator)))));

   function Tail_Model
     (Text : String; Value : Expression_Result; Level : Precedence; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Tail_Model'Result.After = 0
         or else (Tail_Model'Result.After in Value.After .. Text'Last + 1
           and then Tail_Model'Result.Operands >= Value.Operands),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 2);
   function Tail_Model
     (Text : String; Value : Expression_Result; Level : Precedence; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
     (declare Next : constant Expression_Result := Fold_Step
        (Text, Value, Level, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads);
      begin
        (if Next.After <= Value.After then Next
         else Tail_Model (Text, Next, Level, Names, Mask_First, Mask_After,
                          Arrays, Initials, Elaborating, Array_Reads)));

   function Read_Tail
     (Text : String; Value : Expression_Result; Level : Precedence; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => (Runtime => Read_Tail'Result.After = 0
           or else (Read_Tail'Result.After in Value.After .. Text'Last + 1
             and then Read_Tail'Result.Operands >= Value.Operands),
         Static => Read_Tail'Result = Tail_Model
           (Text, Value, Level, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 3);
   function Read_Tail
     (Text : String; Value : Expression_Result; Level : Precedence; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
      Current : Expression_Result := Value;
      Expected : constant Expression_Result := Tail_Model
        (Text, Value, Level, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads)
        with Ghost => Static;
   begin
      loop
         pragma Loop_Invariant
           (Current.After in Value.After .. Text'Last + 1 and then Current.Operands >= Value.Operands);
         pragma Loop_Invariant (Static => Expected = Tail_Model
           (Text, Current, Level, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads));
         pragma Loop_Variant (Increases => Current.After);
         declare
            Next : constant Expression_Result := Fold_Step
              (Text, Current, Level, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads);
            --  A ghost call here exposes the recursive model's defining step
            --  at the current cursor to GNATprove.
            Tail : constant Expression_Result := Tail_Model
              (Text, Current, Level, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads) with Ghost => Static;
         begin
            pragma Assert (Static => Expected = Tail and then Tail =
              (if Next.After <= Current.After then Next
               else Tail_Model (Text, Next, Level, Names, Mask_First, Mask_After,
                                Arrays, Initials, Elaborating, Array_Reads)));
            if Next.After <= Current.After then return Next; end if;
            Current := Next;
         end;
      end loop;
   end Read_Tail;

   function Group_Step
     (Text : String; Value : Expression_Result; Has_Outer : Boolean; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Group_Step'Result.After = 0
         or else (Group_Step'Result.After in Value.After + 1 .. Text'Last + 1
           and then Group_Step'Result.Operands >= Value.Operands),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 0);
   function Group_Step
     (Text : String; Value : Expression_Result; Has_Outer : Boolean; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
     (declare Closed : constant Expression_Result := Close_Result (Text, Value);
      begin
        (if Value.After = 0 or else Closed.After = 0 then Invalid
         elsif not Has_Outer then Closed
         else
           --  The just-closed primary starts the enclosing group. Its term
           --  and sum may continue before the next matching closing token.
           (declare Term : constant Expression_Result := Read_Tail
              (Text, Closed, Multiplying, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads);
            begin (if Term.After = 0 then Invalid
                   else Read_Tail (Text, Term, Adding, Names, Mask_First, Mask_After,
                                   Arrays, Initials, Elaborating, Array_Reads)))));

   function Group_Tail_Model
     (Text : String; Value : Expression_Result; Additional : Natural; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Group_Tail_Model'Result.After = 0
         or else (Group_Tail_Model'Result.After in Value.After + 1 .. Text'Last + 1
           and then Group_Tail_Model'Result.Operands >= Value.Operands),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 1);
   function Group_Tail_Model
     (Text : String; Value : Expression_Result; Additional : Natural; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
     (declare Next : constant Expression_Result := Group_Step
        (Text, Value, Additional > 0, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads);
      begin (if Additional = 0 or else Next.After = 0 then Next
             else Group_Tail_Model (Text, Next, Additional - 1, Names, Mask_First, Mask_After,
                                    Arrays, Initials, Elaborating, Array_Reads)));

   function Read_Closed_Groups
     (Text : String; Value : Expression_Result; Additional : Natural; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => (Runtime => Read_Closed_Groups'Result.After = 0
           or else (Read_Closed_Groups'Result.After in Value.After + 1 .. Text'Last + 1
             and then Read_Closed_Groups'Result.Operands >= Value.Operands),
         Static => Read_Closed_Groups'Result = Group_Tail_Model
           (Text, Value, Additional, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 2);
   function Read_Closed_Groups
     (Text : String; Value : Expression_Result; Additional : Natural; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
      Current : Expression_Result := Value;
      Remaining : Natural := Additional;
      Expected : constant Expression_Result := Group_Tail_Model
        (Text, Value, Additional, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads)
        with Ghost => Static;
   begin
      loop
         pragma Loop_Invariant
           (Current.After in Value.After .. Text'Last + 1 and then Current.Operands >= Value.Operands);
         pragma Loop_Invariant (Static => Expected = Group_Tail_Model
           (Text, Current, Remaining, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads));
         pragma Loop_Variant (Decreases => Remaining);
         declare
            Next : constant Expression_Result := Group_Step
              (Text, Current, Remaining > 0, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads);
            Tail : constant Expression_Result := Group_Tail_Model
              (Text, Current, Remaining, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads) with Ghost => Static;
         begin
            pragma Assert (Static => Expected = Tail and then Tail =
              (if Remaining = 0 or else Next.After = 0 then Next
               else Group_Tail_Model (Text, Next, Remaining - 1, Names, Mask_First, Mask_After,
                                      Arrays, Initials, Elaborating, Array_Reads)));
            if Remaining = 0 or else Next.After = 0 then return Next; end if;
            Current := Next;
            Remaining := Remaining - 1;
         end;
      end loop;
   end Read_Closed_Groups;

   function Read_Group
     (Text : String; Position : Cursor; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
     (declare Opens : constant Opening_Run := Read_Openings (Text, Position);
              Inner : constant Expression_Result := Read_Expression
                (Text, Opens.Position, Names, Mask_First, Mask_After, True,
                 Arrays, Initials, Elaborating, Array_Reads);
      begin (if Inner.After = 0 then Invalid
             else Read_Closed_Groups (Text, Inner, Opens.Additional, Names, Mask_First, Mask_After,
                                      Arrays, Initials, Elaborating, Array_Reads)));

   function Read_Term
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
     (declare Head : constant Expression_Result := Read_Factor
        (Text, Position, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads);
      begin (if Head.After = 0 then Invalid
             else Read_Tail (Text, Head, Multiplying, Names, Mask_First, Mask_After,
                             Arrays, Initials, Elaborating, Array_Reads)));

   function Read_Signed_Term
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Allow_Sign : Boolean; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Read_Signed_Term'Result.After = 0
         or else (Read_Signed_Term'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Signed_Term'Result.Operands > 0),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 4);
   function Read_Signed_Term
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First, Mask_After : Literal_Position; Allow_Sign : Boolean; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Array_Read_Mode) return Expression_Result is
     (declare First : constant Literal_Position := Skip (Text, Position);
      begin
        (if First = 0 or else First > Text'Last then Invalid
         elsif Text (First) not in '+' | '-' then Read_Term
           (Text, First, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads)
         elsif not Allow_Sign then Invalid
         else
           (declare Start : constant Literal_Position := Skip (Text, First + 1);
                    Number : constant Silver_Scalar_Literals.Literal_Result :=
                      Silver_Scalar_Literals.Read_Integer (Text, Start);
            begin
              --  Only the directly negated numeral denotes Integer'First. A
              --  leading sign on a product or quotient applies to the whole term.
              (if Text (First) = '-' and then Number.After /= 0
                 and then Number.Value = Silver_Scalar_Literals.Max_Magnitude
                 and then Binary_After (Text, Skip (Text, Number.After), Multiplying) = 0
               then Literal_Result (Number, True)
               else Unary_Result (Read_Term
                 (Text, Start, Names, Mask_First, Mask_After, Arrays, Initials, Elaborating, Array_Reads),
                 Text (First))))));

   function Read_Expression
     (Text : String; Position : Literal_Position; Names : Environment;
      Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0;
      Allow_Sign : Boolean := True;
      Arrays : Silver_Array_Bindings.Metadata := Silver_Array_Bindings.Empty_Metadata;
      Initials : Silver_Array_Bindings.Element_Array := Silver_Array_Bindings.Empty_Values;
      Elaborating : Boolean := False;
      Array_Reads : Array_Read_Mode := All_Elements) return Expression_Result is
     (declare Head : constant Expression_Result := Read_Signed_Term
        (Text, Position, Names, Mask_First, Mask_After, Allow_Sign,
         Arrays, Initials, Elaborating, Array_Reads);
      begin (if Head.After = 0 then Invalid
             else Read_Tail (Text, Head, Adding, Names, Mask_First, Mask_After,
                             Arrays, Initials, Elaborating, Array_Reads)));
end Silver_Scalar_Expressions;
