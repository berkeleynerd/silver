with Silver_Scalar_Literals;
with Silver_Profile;
with Silver_Output_Lexical;
with Silver_Scalars;
with Silver_Array_Bindings;
with Silver_Package_Bindings;
with Silver_Function_Bindings;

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

   --  State identity follows the defining private declaration; the optional
   --  watched object is a writable actual in the unchanged caller frame.
   package Packages renames Silver_Package_Bindings;
   package Functions renames Silver_Function_Bindings;
   use type Packages.Name_Span;
   use type Packages.State_Set;
   use type Functions.Scalar_Kind;
   type Watched_Object (Present : Boolean := False) is record
      case Present is
         when True =>
            Definition : Packages.Name_Span;
            Kind : Functions.Scalar_Kind;
         when False => null;
      end case;
   end record;
   No_Watched_Object : constant Watched_Object := (Present => False);

   function State_Matches
     (Item : Packages.State_Declaration; Object : Watched_Object) return Boolean is
     (Object.Present and then Item.Name = Object.Definition and then Item.Kind = Object.Kind)
     with Global => null;

   --  First exact match in declaration order, including for raw tables
   --  with duplicate spans. An absent watch has no corresponding state.
   function Private_State_Of
     (Info : Packages.Metadata; Object : Watched_Object) return Packages.State_Id
     with Global => null,
       Post => (Runtime => Private_State_Of'Result <= Info.State_Count,
         Static => (if Private_State_Of'Result = 0 then
           (for all State in 1 .. Info.State_Count =>
             not State_Matches (Info.States (State), Object))
         else State_Matches (Info.States (Private_State_Of'Result), Object)
           and then (for all Earlier in 1 .. Private_State_Of'Result - 1 =>
             not State_Matches (Info.States (Earlier), Object))));

   type Read_Effect is record
      State_Reads : Packages.State_Set;
      Watched_Object, Queries_Validity : Boolean;
      Direct_Callees : Packages.Routine_Set;
   end record;
   No_Reads : constant Read_Effect :=
     (Packages.Empty_State_Set, False, False, Packages.Empty_Routine_Set);
   Validity_Read : constant Read_Effect := (No_Reads with delta Queries_Validity => True);
   function Union_Reads (Left, Right : Read_Effect) return Read_Effect is
     ((Packages.Union (Left.State_Reads, Right.State_Reads),
       Left.Watched_Object or Right.Watched_Object, Left.Queries_Validity or Right.Queries_Validity,
       Packages.Union_Callees (Left.Direct_Callees, Right.Direct_Callees)))
     with Global => null,
       Post => (Static => Union_Reads'Result.Watched_Object = (Left.Watched_Object or Right.Watched_Object)
         and then Union_Reads'Result.Queries_Validity = (Left.Queries_Validity or Right.Queries_Validity)
         and then (for all I in Packages.Routine_Index =>
           Union_Reads'Result.Direct_Callees (I) = (Left.Direct_Callees (I) or Right.Direct_Callees (I)))
         and then (for all State in Packages.State_Index =>
           Union_Reads'Result.State_Reads (State) =
             (Left.State_Reads (State) or Right.State_Reads (State))));

   function Callee_Reads
     (Info : Packages.Metadata; Watch : Watched_Object; Callee : Packages.Routine_Index)
      return Read_Effect is
     (declare State : constant Packages.State_Id := Private_State_Of (Info, Watch);
              May_Read : constant Packages.State_Set := Info.Routines (Callee).May_Read;
      begin (May_Read, State /= 0 and then May_Read (State), False,
             (Packages.Empty_Routine_Set with delta Callee => True)))
     with Global => null,
       Post => (Static => not Callee_Reads'Result.Queries_Validity
         and then (for all I in Packages.Routine_Index =>
           Callee_Reads'Result.Direct_Callees (I) = (I = Callee))
         and then Callee_Reads'Result.State_Reads = Info.Routines (Callee).May_Read
         and then Callee_Reads'Result.Watched_Object =
           (declare State : constant Packages.State_Id := Private_State_Of (Info, Watch);
            begin State /= 0 and then Info.Routines (Callee).May_Read (State)));

   function Object_Read
     (Info : Packages.Metadata; Watch : Watched_Object; Definition : Packages.Name_Span;
      Kind : Functions.Scalar_Kind; Qualified : Boolean) return Read_Effect
     with Global => null,
       Post => (Static => not Object_Read'Result.Queries_Validity
         and then (for all I in Packages.Routine_Index => not Object_Read'Result.Direct_Callees (I))
         and then Packages.Within (Object_Read'Result.State_Reads, Info.State_Count)
         and then (for all State in Packages.State_Index =>
           Object_Read'Result.State_Reads (State) =
             (not Qualified and then State = Private_State_Of (Info, (True, Definition, Kind))))
         and then Object_Read'Result.Watched_Object =
           (not Qualified and then Watch = (True, Definition, Kind))
         and then (declare State : constant Packages.State_Id := Private_State_Of (Info, Watch);
           begin (if State /= 0 then
             Object_Read'Result.Watched_Object = Object_Read'Result.State_Reads (State))));

   type Expression_Result is record
      After : Literal_Position;
      Bounds : Silver_Scalars.Interval;
      Operands : Operand_Count;
      Static : Boolean;
      Reads : Read_Effect;
   end record;
   Invalid : constant Expression_Result := (0, Silver_Scalars.Empty, 0, False, No_Reads);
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
       Post => (Runtime => Read_Array_Attribute'Result.After = 0
         or else (Read_Array_Attribute'Result.After in Position + 1 .. Text'Last + 1
           and then not Silver_Scalars.Is_Empty (Read_Array_Attribute'Result.Bounds)
           and then Read_Array_Attribute'Result.Operands = 1
           and then Read_Array_Attribute'Result.Static),
         Static => (if Read_Array_Attribute'Result.After = 0 then Read_Array_Attribute'Result = Invalid
           else Read_Array_Attribute'Result.Reads = No_Reads));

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
     with Post => (Runtime => Literal_Result'Result.After = 0
       or else (Literal_Result'Result.After = Number.After
         and then Literal_Result'Result.Operands = 1),
         Static => (if Literal_Result'Result.After = 0 then Literal_Result'Result = Invalid
           else Literal_Result'Result.Reads = No_Reads));
   function Unary_Result (Operand : Expression_Result; Operator : Character)
      return Expression_Result
     with Post => (Runtime => Unary_Result'Result.After = 0
       or else (Unary_Result'Result.After = Operand.After
         and then Unary_Result'Result.Operands = Operand.Operands),
         Static => (if Unary_Result'Result.After = 0 then Unary_Result'Result = Invalid
           else Unary_Result'Result.Reads = Operand.Reads));
   function Binary_Result
     (Left, Right : Expression_Result; Operator : Character) return Expression_Result
     with Post => (Runtime => Binary_Result'Result.After = 0
       or else (Binary_Result'Result.After = Right.After
         and then Binary_Result'Result.Operands >= Left.Operands
         and then Binary_Result'Result.Operands >= Right.Operands),
         Static => (if Binary_Result'Result.After = 0 then Binary_Result'Result = Invalid
           else Binary_Result'Result.Reads = Union_Reads (Left.Reads, Right.Reads)));
   function Close_Result (Text : String; Value : Expression_Result) return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1,
       Post => (Runtime => Close_Result'Result.After = 0
         or else (Close_Result'Result.After in Value.After + 1 .. Text'Last + 1
           and then Close_Result'Result.Operands = Value.Operands),
         Static => (if Close_Result'Result.After = 0 then Close_Result'Result = Invalid
           else Close_Result'Result.Reads = Value.Reads));
end Silver_Scalar_Expressions;
