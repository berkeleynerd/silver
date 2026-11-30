with Silver_Scalar_Literals;
with Silver_Profile;
with Silver_Output_Lexical;
with Silver_Scalars;
with Silver_Array_Bindings;

package Silver_Scalar_Expressions with SPARK_Mode => On is
   use Silver_Profile;
   use Silver_Output_Lexical;
   --  A named-subtype object can occupy only seven bytes: A:S:=0;.
   --  Every declaration and scoped binder consumes at least this much source.
   Max_Bindings : constant Positive := Max_Source_Length / 7;
   Max_Operands : constant Positive := 64;
   subtype Binding_Count is Natural range 0 .. Max_Bindings;
   subtype Binding_Index is Positive range 1 .. Max_Bindings;
   subtype Operand_Count is Natural range 0 .. Max_Operands;
   type Binding is record
      First, After : Literal_Position;
      Bounds : Silver_Scalars.Interval;
      Static : Boolean;
      Declared_Bounds : Silver_Scalars.Interval;
      Mutable : Boolean;
      --  Nonzero qualifier spans denote an imported constant. Ordinary local
      --  bindings keep both zero, so P.X and a local X have distinct names.
      Qualifier_First, Qualifier_After : Literal_Position := 0;
   end record;
   Empty_Binding : constant Binding :=
     (0, 0, Silver_Scalars.Empty, False, Silver_Scalars.Empty, False, 0, 0);
   type Binding_Array is array (Binding_Index) of Binding;
   type Environment is record
      Count : Binding_Count;
      Items : Binding_Array;
   end record;
   Empty_Environment : constant Environment := (0, (others => Empty_Binding));
   function Valid_Environment (Text : String; Names : Environment) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;
   function Valid_Environment (Text : String; Names : Environment) return Boolean is
     (for all Index in 1 .. Names.Count =>
        Names.Items (Index).First > 0
        and then Valid_Name_State
          (Text, Names.Items (Index).First, Names.Items (Index).After)
        and then Valid_Name_State
          (Text, Names.Items (Index).Qualifier_First, Names.Items (Index).Qualifier_After));
   function Lookup_Model
     (Text : String; Names : Environment; First, After : Literal_Position;
      Index : Binding_Count;
      Qualifier_First : Literal_Position := 0;
      Qualifier_After : Literal_Position := 0) return Binding_Count
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Environment (Text, Names) and then Index <= Names.Count
         and then First <= Text'Last + 1 and then After <= Text'Last + 1
         and then Valid_Name_State (Text, Qualifier_First, Qualifier_After),
       Post => Lookup_Model'Result <= Index,
       Subprogram_Variant => (Decreases => Index);
   function Lookup
     (Text : String; Names : Environment; First, After : Literal_Position;
      Qualifier_First : Literal_Position := 0;
      Qualifier_After : Literal_Position := 0)
      return Binding_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Environment (Text, Names)
         and then First <= Text'Last + 1 and then After <= Text'Last + 1
         and then Valid_Name_State (Text, Qualifier_First, Qualifier_After),
       Post => (Runtime => Lookup'Result <= Names.Count,
         Static => Lookup'Result = Lookup_Model
           (Text, Names, First, After, Names.Count, Qualifier_First, Qualifier_After));
   function Append (Names : Environment; Item : Binding) return Environment is
     ((Count => Names.Count + 1,
       Items => (Names.Items with delta Names.Count + 1 => Item)))
     with Pre => Names.Count < Max_Bindings;

   --  Elaboration reads exact initialized values. Executable statements use
   --  each mutable object's complete declared range, without flow narrowing.
   function Body_Binding (Item : Binding) return Binding is
     (Item with delta Bounds =>
       (if Item.Mutable then Item.Declared_Bounds else Item.Bounds));
   function Body_Environment (Names : Environment) return Environment
     with Global => null,
       Post => Body_Environment'Result.Count = Names.Count
         and then (for all Index in Binding_Index =>
           Body_Environment'Result.Items (Index) = Body_Binding (Names.Items (Index)));

   type Expression_Result is record
      After : Literal_Position;
      Bounds : Silver_Scalars.Interval;
      Operands : Operand_Count;
      Static : Boolean;
   end record;
   Invalid : constant Expression_Result := (0, Silver_Scalars.Empty, 0, False);
   type Name_Reference is record
      First, After, Qualifier_First, Qualifier_After : Literal_Position := 0;
   end record;
   Invalid_Reference : constant Name_Reference := (others => 0);
   function Read_Reference (Text : String; Position : Literal_Position)
      return Name_Reference
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Runtime => Valid_Name_State
           (Text, Read_Reference'Result.First, Read_Reference'Result.After)
         and then Valid_Name_State
           (Text, Read_Reference'Result.Qualifier_First,
            Read_Reference'Result.Qualifier_After)
         and then (Read_Reference'Result.After = 0
         or else (Read_Reference'Result.First > 0
           and then Read_Reference'Result.First < Read_Reference'Result.After
           and then Read_Reference'Result.After in Position + 1 .. Text'Last + 1)),
         Static => (if Read_Reference'Result.After /= 0 then Position > 0
           and then Trivia_End (Text, Position) < Read_Reference'Result.After));
   type Array_Read_Mode is (All_Elements, Mutable_Elements, No_Elements);
   --  Shape queries remain available when indexed component reads are excluded.
   --  Range_Query selects the discrete-range spelling, never an Integer atom.
   function Read_Array_Attribute
     (Text : String; Position : Literal_Position; Names : Environment;
      Arrays : Silver_Array_Bindings.Metadata;
      Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0;
      Range_Query : Boolean := False) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Silver_Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Read_Array_Attribute'Result.After = 0
         or else (Read_Array_Attribute'Result.After in Position + 1 .. Text'Last + 1
           and then not Silver_Scalars.Is_Empty (Read_Array_Attribute'Result.Bounds)
           and then Read_Array_Attribute'Result.Operands = 1
           and then Read_Array_Attribute'Result.Static);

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
   function Read_Openings (Text : String; Position : Cursor) return Opening_Run
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Runtime => Read_Openings'Result.Position in Position .. Text'Last + 1
           and then Read_Openings'Result.Additional <= Read_Openings'Result.Position - Position,
         Static => Read_Openings'Result = Openings_Model (Text, (Position, 0)));

   function Literal_Result
     (Number : Silver_Scalar_Literals.Literal_Result; Negative : Boolean)
      return Expression_Result
     with Post => Literal_Result'Result.After = 0
       or else (Literal_Result'Result.After = Number.After
         and then Literal_Result'Result.Operands = 1);
   function Unary_Result (Operand : Expression_Result; Operator : Character)
      return Expression_Result
     with Post => Unary_Result'Result.After = 0
       or else (Unary_Result'Result.After = Operand.After
         and then Unary_Result'Result.Operands = Operand.Operands);
   function Binary_Result
     (Left, Right : Expression_Result; Operator : Character) return Expression_Result
     with Post => Binary_Result'Result.After = 0
       or else (Binary_Result'Result.After = Right.After
         and then Binary_Result'Result.Operands >= Left.Operands
         and then Binary_Result'Result.Operands >= Right.Operands);
   function Close_Result (Text : String; Value : Expression_Result) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1,
       Post => Close_Result'Result.After = 0
         or else (Close_Result'Result.After in Value.After + 1 .. Text'Last + 1
           and then Close_Result'Result.Operands = Value.Operands);
end Silver_Scalar_Expressions;
