--  Shared declarations and finite statements use the same bounded expressions.
--  Declarations precede guards; assignments preserve fixed object bounds, so
--  statement sequencing and branch joins preserve all binding length shapes.
with Silver_Profile;
with Silver_Output_Lexical;
with Silver_Path_Facts;
with Silver_Integer_Literals;
with Silver_Names;
with Silver_Scalars;
with Silver_Scalar_Literals;
with Silver_Scalar_Expressions;
with Silver_Array_Bindings;
with Silver_Integer_Image;
with Silver_Length_Intervals;
with Silver_Function_Bindings;
with Silver_Procedure_Bindings;

package body Silver_Output_Profile
  with SPARK_Mode => On
is
   use Silver_Profile;
   use Silver_Output_Lexical;
   package Names renames Silver_Names;
   package Scalars renames Silver_Scalars;
   package Scalar_Expressions renames Silver_Scalar_Expressions;
   package Array_Bindings renames Silver_Array_Bindings;
   package Functions renames Silver_Function_Bindings;
   package Procedures renames Silver_Procedure_Bindings;
   package Packages renames Silver_Package_Bindings;
   package Units renames Silver_Application_Units;
   use type Packages.Name_Span;
   use type Packages.Export_Kind;
   use type Packages.Routine_Kind;
   use type Packages.State_Set;
   use type Units.Span_Array;
   use type Procedures.Metadata;
   use type Procedures.Signature;
   use type Procedures.Formal;
   use type Procedures.Parameter_Mode;
   use type Functions.Scalar_Kind;
   use type Functions.Metadata;
   use type Functions.Signature;
   use type Functions.Formal;
   use type Scalar_Expressions.Array_Read_Mode;
   use type Silver_Scalar_Literals.Literal_Value;
   use type Scalars.Wide;
   use type Scalars.Interval;
   use type Names.Operation_Kind;
   use type Scalar_Expressions.Binding;
   use type Array_Bindings.Binding;
   use type Array_Bindings.Environment;
   use type Array_Bindings.Array_Type;
   use type Functions.Signature_Array;
   use type Functions.Formal_Array;
   use type Procedures.Signature_Array;
   use type Procedures.Formal_Array;
   use type Scalar_Expressions.Binding_Array;
   use type Array_Bindings.Type_Array;
   use type Array_Bindings.Binding_Array;
   use type Array_Bindings.Element_Array;
   package Image_Lengths renames Silver_Integer_Image;
   package Length_Intervals renames Silver_Length_Intervals;

   function Is_Word_Token (Token : Token_Kind) return Boolean is
     (Token in With_Keyword .. End_Keyword | Constant_Keyword | String_Name
        | Arguments_Name | First_Or_Default_Name | If_Keyword
        | Input_Is_Valid_Name | Then_Keyword | Else_Keyword | Elsif_Keyword | Reject_Name
        | And_Keyword | Length_Name | Or_Keyword | Not_Keyword | Null_Keyword
        | Integer_Name | For_Keyword | In_Keyword | Reverse_Keyword | Loop_Keyword | Range_Keyword
        | Array_Keyword | Of_Keyword | Subtype_Keyword | Type_Keyword
        | Boolean_Name | True_Name | False_Name | Xor_Keyword | Character_Name | Function_Keyword | Return_Keyword | Out_Keyword);

   function Spelling (Token : Token_Kind) return String is
     (case Token is
         when With_Keyword => "with",
         when IO_Name => "silver_io",
         when Procedure_Keyword => "procedure",
         when Main_Name => "main",
         when Is_Keyword => "is",
         when Pragma_Keyword => "pragma",
         when SPARK_Mode_Name => "spark_mode",
         when On_Name => "on",
         when Begin_Keyword => "begin",
         when Put_Line_Name => "put_line",
         when End_Keyword => "end",
         when Left_Parenthesis => "(",
         when Right_Parenthesis => ")",
         when Semicolon => ";",
         when Dot => ".",
         when String_Literal => """",
         when Colon => ":",
         when Constant_Keyword => "constant",
         when String_Name => "string",
         when Assignment => ":=",
         when Arguments_Name => "silver_arguments",
         when First_Or_Default_Name => "first_or_default",
         when If_Keyword => "if",
         when Input_Is_Valid_Name => "input_is_valid",
         when Then_Keyword => "then",
         when Else_Keyword => "else",
         when Elsif_Keyword => "elsif",
         when Reject_Name => "reject",
         when Ampersand => "&",
         when And_Keyword => "and",
         when Or_Keyword => "or",
         when Not_Keyword => "not",
         when Not_Equal => "/=",
         when Less => "<",
         when Greater => ">",
         when Greater_Equal => ">=",
         when Apostrophe => "'",
         when Length_Name => "length",
         when Less_Equal => "<=",
         when Capacity_Literal => "0",
         when Equal => "=",
         when Null_Keyword => "null",
         when Integer_Name => "integer",
         when For_Keyword => "for",
         when In_Keyword => "in",
         when Reverse_Keyword => "reverse",
         when Loop_Keyword => "loop",
         when Range_Delimiter => "..",
         when Range_Keyword => "range",
         when Array_Keyword => "array",
         when Type_Keyword => "type",
         when Subtype_Keyword => "subtype",
         when Character_Name => "character",
         when Out_Keyword => "out",
         when Function_Keyword => "function",
         when Return_Keyword => "return",
         when Boolean_Name => "boolean",
         when True_Name => "true",
         when False_Name => "false",
         when Xor_Keyword => "xor",
         when Of_Keyword => "of",
         when Comma => ",",
         when Arrow => "=>",
         when Argument_Declaration | Declarations | Assignment_Target
            | Target_Reference | Dynamic_Reference | Assignment_Value
            | Output_Expression | Comparison_Expression | Statements | Context_Clauses => "_");

   function Tokens (Form : Form_Kind) return Token_Sequence is
     (case Form is
      when Direct_Form =>
         (Context_Clauses, Procedure_Keyword,
          Main_Name, Is_Keyword, Pragma_Keyword, SPARK_Mode_Name,
          Left_Parenthesis, On_Name, Right_Parenthesis, Semicolon,
          Declarations, Begin_Keyword, Statements, End_Keyword, Main_Name, Semicolon),
      when Argument_Form =>
         (Context_Clauses, Procedure_Keyword, Main_Name,
          Is_Keyword, Pragma_Keyword, SPARK_Mode_Name, Left_Parenthesis,
          On_Name, Right_Parenthesis, Semicolon, Argument_Declaration,
          Declarations, Begin_Keyword, Statements, End_Keyword, Main_Name, Semicolon));

   function Normalized (Source : String) return String
     with Global => null, Pre => Source'Length <= Max_Source_Length,
       Post => Normalized'Result'First = 1
         and then Normalized'Result'Length = Source'Length
         and then Normalized'Result = Source
   is
      Text : constant String (1 .. Source'Length) := Source;
   begin
      return Text;
   end Normalized;

   function Allowed_Source (Text : String) return Boolean is
     (for all Item of Text => Is_Allowed_Character (Item));

   subtype Binding_Count is Natural range 0 .. Max_Bindings;
   subtype Binding_Index is Positive range 1 .. Max_Bindings;
   type Binding_Info is record
      First, After, Value_First : Literal_Position;
      Static_Length : Capacity_Value;
      Dynamic, Mutable, Is_Character : Boolean;
      First_Index, Last_Index : Scalars.Value;
   end record;
   Empty_Binding : constant Binding_Info :=
     (First => 0, After => 0, Value_First => 0, Static_Length => 0,
      Dynamic => False, Mutable => False, Is_Character => False,
      First_Index => 1, Last_Index => 0);
   type Binding_Array is array (Binding_Index) of Binding_Info;
   type Binding_Environment is record
      Count : Binding_Count;
      Items : Binding_Array;
   end record;
   Empty_Environment : constant Binding_Environment :=
     (Count => 0, Items => (others => Empty_Binding));

   --  Nonempty bounds grow by at most the source byte capacity per
   --  declaration. Arbitrary null bounds remain exact and do not contribute a
   --  nonempty lower bound to concatenation. This derived ceiling is far below
   --  Integer'Last even after one additional body expression.
   function Fixed_Bounds_Valid
     (Length : Capacity_Value; Dynamic, Is_Character : Boolean;
      First_Index, Last_Index : Scalars.Value; Slot : Binding_Index) return Boolean is
     (if Is_Character then
        not Dynamic and then Length = 1 and then First_Index = 1 and then Last_Index = 1
      elsif Dynamic then Length = 0
      elsif Length = 0 then First_Index > Last_Index
      else First_Index >= 1 and then Last_Index >= First_Index
        and then (Scalars.Wide (Last_Index) - Scalars.Wide (First_Index)) + 1 = Scalars.Wide (Length)
        and then Scalars.Wide (Last_Index) <= Scalars.Wide (Slot) * Scalars.Wide (Max_Source_Length));

   --  A:Boolean:=B; consumes thirteen bytes. Boolean metadata is immutable;
   --  no snapshot stores a predicate's scalar or String refinement facts.
   Max_Boolean_Bindings : constant Positive := Max_Source_Length / 13;
   subtype Boolean_Count is Natural range 0 .. Max_Boolean_Bindings;
   subtype Boolean_Index is Positive range 1 .. Max_Boolean_Bindings;
   type Boolean_Binding is record
      First, After : Literal_Position;
      Mutable : Boolean;
      Qualifier_First, Qualifier_After : Literal_Position := 0;
      Known, Value : Boolean := False;
   end record;
   Empty_Boolean_Binding : constant Boolean_Binding := (0, 0, False, 0, 0, False, False);
   type Boolean_Binding_Array is array (Boolean_Index) of Boolean_Binding;
   type Boolean_Environment is record
      Count : Boolean_Count;
      Items : Boolean_Binding_Array;
   end record;
   Empty_Booleans : constant Boolean_Environment :=
     (0, (others => Empty_Boolean_Binding));
   function Valid_Booleans (Text : String; Booleans : Boolean_Environment) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;
   function Valid_Booleans (Text : String; Booleans : Boolean_Environment) return Boolean is
     (for all Index in 1 .. Booleans.Count =>
        Booleans.Items (Index).First > 0
        and then Valid_Name_State
          (Text, Booleans.Items (Index).First, Booleans.Items (Index).After)
        and then Valid_Name_State
          (Text, Booleans.Items (Index).Qualifier_First, Booleans.Items (Index).Qualifier_After));

   function Valid_Names (Text : String; Names : Binding_Environment) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;
   function Valid_Names (Text : String; Names : Binding_Environment) return Boolean is
     (for all I in 1 .. Names.Count =>
        Names.Items (I).First > 0
        and then Valid_Name_State (Text, Names.Items (I).First, Names.Items (I).After)
        and then Names.Items (I).Value_First <= Text'Last + 1
        and then Fixed_Bounds_Valid
          (Names.Items (I).Static_Length, Names.Items (I).Dynamic, Names.Items (I).Is_Character,
           Names.Items (I).First_Index, Names.Items (I).Last_Index, I));

   --  Every subtype declaration consumes at least the 32 bytes in
   --  subtype S is Integer range 0..0;. The table is declaration metadata;
   --  only its five call-hiding bits enter recursive statement contexts.
   Max_Subtype_Bindings : constant Positive := Max_Source_Length / 32;
   subtype Subtype_Count is Natural range 0 .. Max_Subtype_Bindings;
   subtype Subtype_Index is Positive range 1 .. Max_Subtype_Bindings;
   type Subtype_Binding is record
      First, After : Literal_Position;
      Bounds : Scalars.Interval;
      Qualifier_First, Qualifier_After : Literal_Position := 0;
   end record;
   Empty_Subtype_Binding : constant Subtype_Binding := (0, 0, Scalars.Empty, 0, 0);
   type Subtype_Binding_Array is array (Subtype_Index) of Subtype_Binding;
   subtype Subtype_Visibility is Names.Operation_Set;
   use type Names.Operation_Set;
   type Subtype_Environment is record
      Count : Subtype_Count;
      Items : Subtype_Binding_Array;
      Hidden_Calls : Subtype_Visibility;
      True_Hidden, False_Hidden : Boolean;
   end record;
   Empty_Subtypes : constant Subtype_Environment :=
     (0, (others => Empty_Subtype_Binding), (others => False), False, False);
   function Valid_Subtypes (Text : String; Subtypes : Subtype_Environment) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;
   function Valid_Subtypes (Text : String; Subtypes : Subtype_Environment) return Boolean is
     (for all Index in 1 .. Subtypes.Count =>
        Subtypes.Items (Index).First > 0
        and then Valid_Name_State
          (Text, Subtypes.Items (Index).First, Subtypes.Items (Index).After)
        and then Valid_Name_State
          (Text, Subtypes.Items (Index).Qualifier_First, Subtypes.Items (Index).Qualifier_After)
        and then not Scalars.Is_Empty (Subtypes.Items (Index).Bounds));

   type Hidden_Marks is record
      Integer_Hidden, Boolean_Hidden, Character_Hidden : Boolean;
      True_Hidden, False_Hidden : Boolean;
      IO_Hidden, Arguments_Hidden : Boolean;
      Hidden_Calls : Names.Operation_Set;
   end record;
   No_Hidden_Marks : constant Hidden_Marks := (Hidden_Calls => Names.No_Operations, others => False);
   type Parser_State is record
      Position : Literal_Position;
      Context_First : Cursor := 1;
      Package_First, Package_After : Literal_Position := 0;
      Functions : Silver_Function_Bindings.Metadata;
      Procedures : Silver_Procedure_Bindings.Metadata;
      Pure, Assigned_In_Functions : Boolean;
      Direct_Uses : Names.Operation_Set := Names.No_Operations;
      Direct_Callees : Packages.Routine_Set := Packages.Empty_Routine_Set;
      Hiding : Hidden_Marks;
      First_Parameter : Silver_Function_Bindings.Formal_Count;
      First_Procedure_Parameter : Silver_Procedure_Bindings.Formal_Count;
      Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment;
      Array_Names : Array_Bindings.Environment;
      Subtype_Names : Subtype_Environment;
      Boolean_Names : Boolean_Environment;
      Dynamic_First, Dynamic_After : Literal_Position;
      Target : Binding_Count;
      Capacity : Capacity_Value;
   end record;
   Initial_State : constant Parser_State :=
     (Position => 1, Context_First => 1, Package_First => 0, Package_After => 0, Functions => Functions.Empty_Metadata, Procedures => Procedures.Empty_Metadata,
      Pure => False, Assigned_In_Functions => False, Direct_Uses => Names.No_Operations,
      Direct_Callees => Packages.Empty_Routine_Set, Hiding => No_Hidden_Marks,
      First_Parameter => 0, First_Procedure_Parameter => 0, Names => Empty_Environment,
      Scalar_Names => Scalar_Expressions.Empty_Environment,
      Array_Names => Array_Bindings.Empty_Environment, Subtype_Names => Empty_Subtypes,
      Boolean_Names => Empty_Booleans, Dynamic_First => 0,
      Dynamic_After => 0, Target => 0, Capacity => Max_Source_Length);
   Invalid_State : constant Parser_State :=
     (Position => 0, Context_First => 1, Package_First => 0, Package_After => 0, Functions => Functions.Empty_Metadata, Procedures => Procedures.Empty_Metadata,
      Pure => False, Assigned_In_Functions => False, Direct_Uses => Names.No_Operations,
      Direct_Callees => Packages.Empty_Routine_Set, Hiding => No_Hidden_Marks,
      First_Parameter => 0, First_Procedure_Parameter => 0, Names => Empty_Environment,
      Scalar_Names => Scalar_Expressions.Empty_Environment,
      Array_Names => Array_Bindings.Empty_Environment, Subtype_Names => Empty_Subtypes,
      Boolean_Names => Empty_Booleans, Dynamic_First => 0,
      Dynamic_After => 0, Target => 0, Capacity => 0);

   function Valid_Mutable_Bounds (Scalar_Names : Scalar_Expressions.Environment) return Boolean is
     (for all Index in 1 .. Scalar_Names.Count =>
       (if Scalar_Names.Items (Index).Mutable then
          not Scalars.Is_Empty (Scalar_Names.Items (Index).Bounds)
          and then Scalar_Names.Items (Index).Bounds.Lower >= Scalar_Names.Items (Index).Declared_Bounds.Lower
          and then Scalar_Names.Items (Index).Bounds.Upper <= Scalar_Names.Items (Index).Declared_Bounds.Upper));
   function Valid_Declaration_Values
     (Scalar_Names : Scalar_Expressions.Environment; Count : Scalar_Expressions.Binding_Count)
      return Boolean is
     (Count <= Scalar_Names.Count
      and then (for all Index in 1 .. Count => not Scalars.Is_Empty (Scalar_Names.Items (Index).Bounds)));
   function Valid_State (Text : String; State : Parser_State) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;
   function Valid_State (Text : String; State : Parser_State) return Boolean is
     (State.Position <= Text'Last + 1
      and then State.Context_First <= Text'Last + 1
      and then Valid_Name_State (Text, State.Package_First, State.Package_After)
      and then Functions.Valid_Metadata (Text, State.Functions)
      and then Procedures.Valid_Metadata (Text, State.Procedures)
      and then State.First_Parameter <= State.Functions.Parameter_Count + 1
      and then State.First_Procedure_Parameter <= State.Procedures.Parameter_Count + 1
      and then Valid_Names (Text, State.Names)
      and then Scalar_Expressions.Valid_Environment (Text, State.Scalar_Names)
      and then Array_Bindings.Valid_Environment (Text, State.Array_Names)
      and then Valid_Subtypes (Text, State.Subtype_Names)
      and then Valid_Booleans (Text, State.Boolean_Names)
      and then Valid_Mutable_Bounds (State.Scalar_Names)
      and then Valid_Declaration_Values (State.Scalar_Names, State.Scalar_Names.Count)
      and then Valid_Name_State (Text, State.Dynamic_First, State.Dynamic_After)
      and then State.Target <= State.Names.Count);

   function Function_Hides
     (Text : String; Catalog : Functions.Metadata; Word : String) return Boolean is
     (for some Index in 1 .. Catalog.Count =>
        Name_Is (Text, Catalog.Items (Index).First, Catalog.Items (Index).After, Word))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Functions.Valid_Metadata (Text, Catalog)
         and then Word'First = 1 and then Word'Length in 1 .. Max_Source_Length;
   function Formal_Hides
     (Text : String; State : Parser_State; First, After : Literal_Position) return Boolean is
     (First > 0 and then After > First and then
       ((State.First_Parameter /= 0 and then
         (for some Index in State.First_Parameter .. State.Functions.Parameter_Count =>
            Equal_Name (Text, State.Functions.Parameters (Index).First,
                        State.Functions.Parameters (Index).After, First, After)))
        or else (State.First_Procedure_Parameter /= 0 and then
         (for some Index in State.First_Procedure_Parameter .. State.Procedures.Parameter_Count =>
            Equal_Name (Text, State.Procedures.Parameters (Index).First,
                        State.Procedures.Parameters (Index).After, First, After)))))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State)
         and then First <= Text'Last + 1 and then After <= Text'Last + 1;

   --  These executable lexical adapters preserve the established functional
   --  lexical meanings. Zero is failure and is propagated by every adapter.
   function Skip_At (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Static => Skip_At'Result <= Text'Last + 1
         and then ( Skip_At'Result =
           (if Position = 0 then 0 else Trivia_End (Text, Position))));
   function Skip_At (Text : String; Position : Literal_Position) return Literal_Position is
      Next : Cursor;
   begin
      if Position = 0 then return 0; end if;
      Next := Position;
      Skip_Trivia (Text, Next);
      return Next;
   end Skip_At;

   function Name_After (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Static => (Name_After'Result = 0
         or else Name_After'Result in Position + 1 .. Text'Last + 1)
         and then ( Name_After'Result =
           (if Position = 0 then 0 else Identifier_End (Text, Position))));
   function Name_After (Text : String; Position : Literal_Position) return Literal_Position is
      Next : Cursor;
      Matched : Boolean;
   begin
      if Position = 0 then return 0; end if;
      Next := Position;
      Match_Identifier (Text, Next, Matched);
      return (if Matched then Next else 0);
   end Name_After;

   function Fixed_After
     (Text : String; Position : Literal_Position; Token : Token_Kind)
      return Literal_Position
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => Fixed_After'Result = 0
         or else Fixed_After'Result in Position + 1 .. Text'Last + 1;
   function Fixed_After
     (Text : String; Position : Literal_Position; Token : Token_Kind)
      return Literal_Position is
     (if Position = 0 then 0
      elsif Token_At (Text, Trivia_End (Text, Position), Spelling (Token), Is_Word_Token (Token))
      then Trivia_End (Text, Position) + Spelling (Token)'Length else 0);

   procedure Match_Token
     (Text : String; Position : in out Cursor; Token : Token_Kind;
      Matched : out Boolean)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Static => Position <= Text'Last + 1
         and then Matched = Token_At
           (Text, Position'Old, Spelling (Token), Is_Word_Token (Token))
         and then (if Matched then Position = Position'Old + Spelling (Token)'Length
           else Position = Position'Old))
   is
      Word : constant String := Spelling (Token);
   begin
      Matched := False;
      if Word'Length > (Text'Last - Position) + 1 then return; end if;
      for Index in Word'Range loop
         pragma Loop_Invariant
           (Static => (for all Previous in Word'First .. Index - 1 =>
             Lowercase (Text ((Position + Previous) - 1)) = Word (Previous)));
         if Lowercase (Text ((Position + Index) - 1)) /= Word (Index) then
            return;
         end if;
      end loop;
      if Is_Word_Token (Token) and then Position + Word'Length <= Text'Last
        and then Is_Identifier_Character (Text (Position + Word'Length))
      then return; end if;
      Position := Position + Word'Length;
      Matched := True;
   end Match_Token;

   function Take_Token
     (Text : String; Position : Literal_Position; Token : Token_Kind)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Static => (Take_Token'Result = 0
         or else Take_Token'Result in Position + 1 .. Text'Last + 1)
         and then ( Take_Token'Result = Fixed_After (Text, Position, Token)));
   function Take_Token
     (Text : String; Position : Literal_Position; Token : Token_Kind)
      return Literal_Position
   is
      Next : Cursor;
      Matched : Boolean;
   begin
      if Position = 0 then return 0; end if;
      Next := Position;
      Skip_Trivia (Text, Next);
      Match_Token (Text, Next, Token, Matched);
      return (if Matched then Next else 0);
   end Take_Token;

   function Lookup_From
     (Text : String; Names : Binding_Environment; First, After : Cursor;
      Index : Positive) return Binding_Count
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Names (Text, Names)
         and then First < After and then After <= Text'Last + 1
         and then Index <= Names.Count + 1,
       Post => Lookup_From'Result <= Names.Count,
       Subprogram_Variant => (Increases => Index);
   function Lookup_From
     (Text : String; Names : Binding_Environment; First, After : Cursor;
      Index : Positive) return Binding_Count is
     (if Index > Names.Count then 0
      elsif Equal_Name (Text, Names.Items (Index).First, Names.Items (Index).After, First, After)
      then Index else Lookup_From (Text, Names, First, After, Index + 1));

   function Lookup_Name
     (Text : String; Names : Binding_Environment; First, After : Literal_Position)
      return Binding_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Names (Text, Names)
         and then First <= Text'Last + 1 and then After <= Text'Last + 1,
       Post => (Static => Lookup_Name'Result <= Names.Count
         and then ( Lookup_Name'Result =
           (if First = 0 or else After <= First then 0
            else Lookup_From (Text, Names, First, After, 1))));
   function Lookup_Name
     (Text : String; Names : Binding_Environment; First, After : Literal_Position)
      return Binding_Count
   is
      Index : Positive := 1;
   begin
      if First = 0 or else After <= First then return 0; end if;
      while Index <= Names.Count loop
         pragma Loop_Invariant (Index <= Names.Count + 1);
         pragma Loop_Invariant (Static =>
           Lookup_From (Text, Names, First, After, 1) =
             Lookup_From (Text, Names, First, After, Index));
         pragma Loop_Variant (Increases => Index);
         if Equal_Name (Text, Names.Items (Index).First, Names.Items (Index).After, First, After)
         then return Index; end if;
         Index := Index + 1;
      end loop;
      return 0;
   end Lookup_Name;

   function Lookup_Subtype_Model
     (Text : String; Subtypes : Subtype_Environment; First, After : Literal_Position;
      Index : Subtype_Count;
      Qualifier_First, Qualifier_After : Literal_Position := 0) return Subtype_Count
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Subtypes (Text, Subtypes) and then Index <= Subtypes.Count
         and then First <= Text'Last + 1 and then After <= Text'Last + 1
         and then Valid_Name_State (Text, Qualifier_First, Qualifier_After),
       Post => Lookup_Subtype_Model'Result <= Index,
       Subprogram_Variant => (Decreases => Index);
   function Lookup_Subtype_Model
     (Text : String; Subtypes : Subtype_Environment; First, After : Literal_Position;
      Index : Subtype_Count;
      Qualifier_First, Qualifier_After : Literal_Position := 0) return Subtype_Count is
     (if First = 0 or else After <= First or else Index = 0 then 0
      elsif Equal_Name (Text, Subtypes.Items (Index).First, Subtypes.Items (Index).After,
                        First, After)
        and then (if Qualifier_First = 0 then Subtypes.Items (Index).Qualifier_First = 0
          else Subtypes.Items (Index).Qualifier_First > 0
            and then Equal_Name (Text, Subtypes.Items (Index).Qualifier_First,
              Subtypes.Items (Index).Qualifier_After, Qualifier_First, Qualifier_After))
      then Index else Lookup_Subtype_Model (Text, Subtypes, First, After, Index - 1, Qualifier_First, Qualifier_After));
   function Lookup_Subtype
     (Text : String; Subtypes : Subtype_Environment; First, After : Literal_Position;
      Qualifier_First, Qualifier_After : Literal_Position := 0)
      return Subtype_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Subtypes (Text, Subtypes)
         and then First <= Text'Last + 1 and then After <= Text'Last + 1
         and then Valid_Name_State (Text, Qualifier_First, Qualifier_After),
       Post => (Runtime => Lookup_Subtype'Result <= Subtypes.Count,
         Static => Lookup_Subtype'Result =
           Lookup_Subtype_Model (Text, Subtypes, First, After, Subtypes.Count, Qualifier_First, Qualifier_After));
   function Lookup_Subtype
     (Text : String; Subtypes : Subtype_Environment; First, After : Literal_Position;
      Qualifier_First, Qualifier_After : Literal_Position := 0)
      return Subtype_Count is
      Index : Subtype_Count := Subtypes.Count;
   begin
      if First = 0 or else After <= First then return 0; end if;
      while Index > 0 loop
         pragma Loop_Invariant (Index <= Subtypes.Count);
         pragma Loop_Invariant (Static =>
           Lookup_Subtype_Model (Text, Subtypes, First, After, Subtypes.Count, Qualifier_First, Qualifier_After)
             = Lookup_Subtype_Model (Text, Subtypes, First, After, Index, Qualifier_First, Qualifier_After));
         pragma Loop_Variant (Decreases => Index);
         if Equal_Name (Text, Subtypes.Items (Index).First, Subtypes.Items (Index).After,
                        First, After)
           and then (if Qualifier_First = 0 then Subtypes.Items (Index).Qualifier_First = 0
          else Subtypes.Items (Index).Qualifier_First > 0
            and then Equal_Name (Text, Subtypes.Items (Index).Qualifier_First,
              Subtypes.Items (Index).Qualifier_After, Qualifier_First, Qualifier_After))
         then return Index; end if;
         Index := Index - 1;
      end loop;
      return 0;
   end Lookup_Subtype;

   function Lookup_Boolean_Model
     (Text : String; Booleans : Boolean_Environment; First, After : Literal_Position;
      Index : Boolean_Count;
      Qualifier_First, Qualifier_After : Literal_Position := 0) return Boolean_Count
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Booleans (Text, Booleans) and then Index <= Booleans.Count
         and then First <= Text'Last + 1 and then After <= Text'Last + 1
         and then Valid_Name_State (Text, Qualifier_First, Qualifier_After),
       Post => Lookup_Boolean_Model'Result <= Index,
       Subprogram_Variant => (Decreases => Index);
   function Lookup_Boolean_Model
     (Text : String; Booleans : Boolean_Environment; First, After : Literal_Position;
      Index : Boolean_Count;
      Qualifier_First, Qualifier_After : Literal_Position := 0) return Boolean_Count is
     (if First = 0 or else After <= First or else Index = 0 then 0
      elsif Equal_Name (Text, Booleans.Items (Index).First, Booleans.Items (Index).After,
                        First, After)
        and then (if Qualifier_First = 0 then Booleans.Items (Index).Qualifier_First = 0
          else Booleans.Items (Index).Qualifier_First > 0
            and then Equal_Name (Text, Booleans.Items (Index).Qualifier_First,
              Booleans.Items (Index).Qualifier_After, Qualifier_First, Qualifier_After))
      then Index else Lookup_Boolean_Model (Text, Booleans, First, After, Index - 1, Qualifier_First, Qualifier_After));
   function Lookup_Boolean
     (Text : String; Booleans : Boolean_Environment; First, After : Literal_Position;
      Qualifier_First, Qualifier_After : Literal_Position := 0)
      return Boolean_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Booleans (Text, Booleans)
         and then First <= Text'Last + 1 and then After <= Text'Last + 1
         and then Valid_Name_State (Text, Qualifier_First, Qualifier_After),
       Post => (Runtime => Lookup_Boolean'Result <= Booleans.Count,
         Static => Lookup_Boolean'Result =
           Lookup_Boolean_Model (Text, Booleans, First, After, Booleans.Count, Qualifier_First, Qualifier_After));
   function Lookup_Boolean
     (Text : String; Booleans : Boolean_Environment; First, After : Literal_Position;
      Qualifier_First, Qualifier_After : Literal_Position := 0)
      return Boolean_Count is
      Index : Boolean_Count := Booleans.Count;
   begin
      if First = 0 or else After <= First then return 0; end if;
      while Index > 0 loop
         pragma Loop_Invariant (Index <= Booleans.Count);
         pragma Loop_Invariant (Static =>
           Lookup_Boolean_Model (Text, Booleans, First, After, Booleans.Count, Qualifier_First, Qualifier_After)
             = Lookup_Boolean_Model (Text, Booleans, First, After, Index, Qualifier_First, Qualifier_After));
         pragma Loop_Variant (Decreases => Index);
         if Equal_Name (Text, Booleans.Items (Index).First, Booleans.Items (Index).After,
                        First, After)
           and then (if Qualifier_First = 0 then Booleans.Items (Index).Qualifier_First = 0
          else Booleans.Items (Index).Qualifier_First > 0
            and then Equal_Name (Text, Booleans.Items (Index).Qualifier_First,
              Booleans.Items (Index).Qualifier_After, Qualifier_First, Qualifier_After))
         then return Index; end if;
         Index := Index - 1;
      end loop;
      return 0;
   end Lookup_Boolean;

   function Boolean_Hides_Integer (Text : String; Booleans : Boolean_Environment) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Booleans (Text, Booleans);
   function Boolean_Hides_Integer (Text : String; Booleans : Boolean_Environment) return Boolean is
     (for some Index in 1 .. Booleans.Count =>
        Booleans.Items (Index).Qualifier_First = 0 and then
        Name_Is (Text, Booleans.Items (Index).First, Booleans.Items (Index).After, "integer"));

   type Value_Result is record
      After, Value_First : Literal_Position;
      Minimum_Length, Static_Length : Capacity_Value;
      Dynamic_Seen, Nonliteral_Seen, Empty_Value : Boolean;
      Reference : Binding_Count;
      Operands : Natural range 0 .. Max_Expression_Operands;
      First_Index, Last_Index : Scalars.Interval;
      Reads : Scalar_Expressions.Read_Effect;
   end record;
   Invalid_Value : constant Value_Result :=
     (After => 0, Value_First => 0, Minimum_Length => 0, Static_Length => 0,
      Dynamic_Seen => False, Nonliteral_Seen => False, Empty_Value => False, Reference => 0, Operands => 0,
      Reads => Scalar_Expressions.No_Reads,
      First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (0));
   function Literal_At (Text : String; Position : Literal_Position) return Value_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => (Static => Literal_At'Result.Value_First <= Text'Last + 1
         and then (Literal_At'Result.After = 0
           or else Literal_At'Result.After in Position + 1 .. Text'Last + 1)
         and then not Literal_At'Result.Dynamic_Seen
         and then Literal_At'Result.Reference = 0
         and then ( Literal_At'Result =
           (if Position /= 0 and then Position <= Text'Last
              and then Text (Position) = Character'Val (34)
              and then Literal_End (Text, Position + 1) /= 0
            then (After => Literal_End (Text, Position + 1), Value_First => Position + 1,
                  Minimum_Length => Literal_Length (Text, Position + 1),
                  Static_Length => Literal_Length (Text, Position + 1),
                  Dynamic_Seen => False, Nonliteral_Seen => False, Empty_Value => False, Reference => 0, Operands => 1,
                  Reads => Scalar_Expressions.No_Reads,
                  First_Index => Scalars.Singleton (1),
                  Last_Index => Scalars.Singleton (Scalars.Value (Literal_Length (Text, Position + 1))))
            else Invalid_Value)));
   function Literal_At (Text : String; Position : Literal_Position) return Value_Result is
      Next : Cursor;
      Length : Capacity_Value;
      Matched : Boolean;
   begin
      if Position = 0 then return Invalid_Value; end if;
      Next := Position;
      Match_Sized_Literal (Text, Next, Matched, Length);
      if not Matched then return Invalid_Value; end if;
      return (After => Next, Value_First => Position + 1,
              Minimum_Length => Length, Static_Length => Length,
              Dynamic_Seen => False, Nonliteral_Seen => False, Empty_Value => False, Reference => 0, Operands => 1,
              Reads => Scalar_Expressions.No_Reads,
              First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (Scalars.Value (Length)));
   end Literal_At;

   --  Character literals contain one graphic ASCII byte between apostrophes.
   --  This includes the three-apostrophe spelling of the apostrophe character.
   function Character_Literal_After
     (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => Character_Literal_After'Result = 0
         or else Character_Literal_After'Result = Position + 3;
   function Character_Literal_After
     (Text : String; Position : Literal_Position) return Literal_Position is
     (if Position /= 0 and then Position + 2 <= Text'Last
        and then Text (Position) = Character'Val (39)
        and then Text (Position + 1) in ' ' .. '~'
        and then Text (Position + 2) = Character'Val (39)
      then Position + 3 else 0);

   --  A native conditional fact can override the endpoint interval used by
   --  admission, even in an unreachable arm. In these source contexts slices
   --  therefore require Ada-static endpoints. Scan tokens, not identifier or
   --  literal substrings; the Boolean-chain suffix is deliberately conservative.
   function Guarded_At
     (Text : String; Position : Cursor; Limit : Literal_Position;
      Depth : Natural; Chained, Ending : Boolean) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Limit <= Text'Last + 1
         and then Depth <= Max_Source_Length,
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position);
   function Guarded_At
     (Text : String; Position : Cursor; Limit : Literal_Position;
      Depth : Natural; Chained, Ending : Boolean) return Boolean is
      First : constant Literal_Position := Skip_At (Text, Position);
      After : constant Literal_Position := Name_After (Text, First);
      Character_After : constant Literal_Position := Character_Literal_After (Text, First);
      Quoted_After : constant Literal_Position := Literal_At (Text, First).After;
      Next_Chained : constant Boolean :=
        Chained or else (After > First
          and then (Name_Is (Text, First, After, "and")
            or else Name_Is (Text, First, After, "or")
            or else Name_Is (Text, First, After, "xor")));
      Next_Ending : constant Boolean :=
        After > First and then Name_Is (Text, First, After, "end");
      After_Punctuation : constant Boolean :=
        Chained and then (First > Text'Last or else Text (First) /= ';');
   begin
      return (if First >= Limit then Depth /= 0 or else Chained
         elsif Character_After > First then
           Guarded_At (Text, Character_After, Limit, Depth, Chained, False)
         elsif Quoted_After > First then
           Guarded_At (Text, Quoted_After, Limit, Depth, Chained, False)
         elsif After > First then
           (if Name_Is (Text, First, After, "if") then
              (if Ending and then Depth /= 0 then
                 Guarded_At (Text, After, Limit, Depth - 1, Chained, False)
               elsif Ending then Guarded_At (Text, After, Limit, 0, Chained, False)
               elsif Depth = Max_Source_Length then True
               else Guarded_At (Text, After, Limit, Depth + 1, Chained, False))
            else Guarded_At (Text, After, Limit, Depth, Next_Chained, Next_Ending))
         else Guarded_At (Text, First + 1, Limit, Depth,
           After_Punctuation, False));
   end Guarded_At;

   --  Look only at delimiters belonging to the current operand. A Boolean
   --  relation can be enclosed by several leading groups. Operators inside a
   --  postfix argument or an index belong to that nested operand instead.
   type Group_Mark is (Boolean_Operator, Index_Range, Matching_Close);
   type Group_Cursor is record
      Position : Literal_Position;
      Leading_Groups, Nested : Natural range 0 .. Max_Source_Length;
      At_Start, Found : Boolean;
   end record;
   No_Group_Mark : constant Group_Cursor := (0, 0, 0, False, False);
   Has_Group_Mark : constant Group_Cursor := (0, 0, 0, False, True);

   function Valid_Group_Cursor (Text : String; State : Group_Cursor) return Boolean is
     (State.Position <= Text'Last + 1 and then (State.Position = 0
      or else State.Leading_Groups + State.Nested < State.Position))
     with Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;

   function Group_Mark_Step (Text : String; State : Group_Cursor; Mark : Group_Mark) return Group_Cursor
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Group_Cursor (Text, State),
       Post => Valid_Group_Cursor (Text, Group_Mark_Step'Result)
         and then (Group_Mark_Step'Result.Position = 0
           or else Group_Mark_Step'Result.Position > State.Position);
   function Group_Mark_Step (Text : String; State : Group_Cursor; Mark : Group_Mark) return Group_Cursor is
      First : constant Literal_Position := Skip_At (Text, State.Position);
      Next : Group_Cursor := State;
      After : Literal_Position;
   begin
      if First = 0 or else First > Text'Last then return No_Group_Mark; end if;
      Next.Position := First + 1;
      Next.At_Start := False;
      if Text (First) = Character'Val (34) then
         Next.Position := Literal_At (Text, First).After;
         if Next.Position = 0 then return No_Group_Mark; end if;
      elsif Text (First) = Character'Val (39) then
         After := Character_Literal_After (Text, First);
         if After /= 0 then Next.Position := After; end if;
      elsif Text (First) = Character'Val (40) then
         if State.At_Start then
            Next.Leading_Groups := State.Leading_Groups + 1;
            Next.At_Start := True;
         else Next.Nested := State.Nested + 1;
         end if;
      elsif Text (First) = ')' then
         if State.Nested > 0 then Next.Nested := State.Nested - 1;
         elsif State.Leading_Groups > 0 then Next.Leading_Groups := State.Leading_Groups - 1;
         elsif Mark = Matching_Close then return Has_Group_Mark;
         else return No_Group_Mark;
         end if;
      elsif Text (First) = '=' and then First < Text'Last and then Text (First + 1) = '>' then
         Next.Position := First + 2;
      elsif Mark = Boolean_Operator and then State.Nested = 0 and then Text (First) in '=' | '<' | '>' then
         return Has_Group_Mark;
      elsif Mark = Index_Range and then State.Nested = 0 and then First < Text'Last
        and then Text (First) = '.' and then Text (First + 1) = '.' then
         return Has_Group_Mark;
      elsif Is_Letter (Text (First)) then
         After := Name_After (Text, First);
         if After /= 0 then
            if Mark = Boolean_Operator and then State.Nested = 0
              and then (Name_Is (Text, First, After, "and") or else Name_Is (Text, First, After, "or")
                or else Name_Is (Text, First, After, "xor") or else Name_Is (Text, First, After, "not"))
            then return Has_Group_Mark; end if;
            Next.Position := After;
         end if;
      end if;
      return Next;
   end Group_Mark_Step;

   function Group_Mark_Model (Text : String; State : Group_Cursor; Mark : Group_Mark) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Group_Cursor (Text, State),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position);
   function Group_Mark_Model (Text : String; State : Group_Cursor; Mark : Group_Mark) return Boolean is
     (declare Next : constant Group_Cursor := Group_Mark_Step (Text, State, Mark);
      begin (if Next.Position = 0 then Next.Found else Group_Mark_Model (Text, Next, Mark)));

   function Group_Contains (Text : String; Start : Literal_Position; Mark : Group_Mark) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Start <= Text'Last + 1,
       Post => (Static => Group_Contains'Result =
         Group_Mark_Model (Text, (Start, 0, 0, Mark = Boolean_Operator, False), Mark));
   function Group_Contains (Text : String; Start : Literal_Position; Mark : Group_Mark) return Boolean is
      State : Group_Cursor := (Start, 0, 0, Mark = Boolean_Operator, False);
      Expected : constant Boolean := Group_Mark_Model (Text, State, Mark) with Ghost => Static;
   begin
      loop
         pragma Loop_Invariant (Valid_Group_Cursor (Text, State));
         pragma Loop_Invariant (Static => Expected = Group_Mark_Model (Text, State, Mark));
         pragma Loop_Variant (Increases => State.Position);
         declare
            Next : constant Group_Cursor := Group_Mark_Step (Text, State, Mark);
            Tail : constant Boolean := Group_Mark_Model (Text, State, Mark) with Ghost => Static;
         begin
            pragma Assert (Static => Expected = Tail and then Tail =
              (if Next.Position = 0 then Next.Found else Group_Mark_Model (Text, Next, Mark)));
            if Next.Position = 0 then return Next.Found; end if;
            State := Next;
         end;
      end loop;
   end Group_Contains;

   type Body_Context is record
      Context_First : Cursor := 1;
      Package_First, Package_After : Literal_Position := 0;
      Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment;
      Array_Names : Array_Bindings.Metadata;
      Subtype_Hiding : Subtype_Visibility;
      IO_Hidden, Arguments_Hidden, Procedure_Effects : Boolean;
      Boolean_Names : Boolean_Environment;
      True_Hidden, False_Hidden, Elaborating, Pure, Integer_Hidden : Boolean;
      Mask_First, Mask_After : Literal_Position;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Dynamic_First, Dynamic_After : Literal_Position;
   end record;
   No_Body_Context : constant Body_Context :=
     (Context_First => 1, Package_First => 0, Package_After => 0,
      Names => Empty_Environment, Scalar_Names => Scalar_Expressions.Empty_Environment,
      Array_Names => Array_Bindings.Empty_Metadata, Subtype_Hiding => (others => False),
      IO_Hidden => False, Arguments_Hidden => False, Procedure_Effects => False,
      Boolean_Names => Empty_Booleans, True_Hidden => False, False_Hidden => False,
      Elaborating => False, Pure => False, Integer_Hidden => False, Mask_First => 0, Mask_After => 0,
      Declaration_Count => 0, Dynamic_First => 0, Dynamic_After => 0);
   function Valid_Context (Text : String; Context : Body_Context) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;

   function Call_After
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Operation : Names.Operation_Kind; Mask : Packages.Name_Span := Packages.No_Name)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Position <= Text'Last + 1,
       Post => Call_After'Result = 0 or else Call_After'Result in Position + 1 .. Text'Last + 1;
   function Call_After
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Operation : Names.Operation_Kind; Mask : Packages.Name_Span := Packages.No_Name)
      return Literal_Position is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
              After : constant Literal_Position := Name_After (Text, First);
              Local_Hides : constant Boolean :=
                Packages.Same_Name (Text, (First, After), (Context.Mask_First, Context.Mask_After))
                or else Packages.Same_Name (Text, (First, After), Mask)
                or else Lookup_Name (Text, Context.Names, First, After) /= 0
                or else Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After) /= 0
                or else Array_Bindings.Lookup (Text, Context.Array_Names, First, After) /= 0
                or else Array_Bindings.Lookup_Type (Text, Context.Array_Names.Types, First, After) /= 0
                or else Lookup_Boolean (Text, Context.Boolean_Names, First, After) /= 0;
      begin Names.Operation_After
        (Text, Position, Operation, Local_Hides or Context.Subtype_Hiding (Operation),
         Context.Context_First, Context.Package_First, Context.Package_After,
         Local_Hides or (if Operation in Names.Output_Call | Names.Partial_Output_Call
                         then Context.IO_Hidden else Context.Arguments_Hidden)));

   package Paths renames Silver_Path_Facts;
   use type Paths.Context;
   use type Paths.Comparison;
   use type Scalar_Expressions.Expression_Result;
   use type Scalar_Expressions.Read_Effect;
   use type Scalar_Expressions.Watched_Object;
   use type Scalar_Expressions.Environment;
   use type Array_Bindings.Metadata;
   type Interval_Vector is array (Positive range <>) of Scalars.Interval;
   type Scalar_Flow (Count : Scalar_Expressions.Binding_Count) is record
      Path : Paths.Context;
      Values : Interval_Vector (1 .. Count);
   end record;
   No_Scalar_Flow : constant Scalar_Flow (0) :=
     (Count => 0, Path => Paths.Empty_Context, Values => (others => Scalars.Empty));

   function Valid_Flow (Context : Body_Context; Facts : Scalar_Flow) return Boolean
     with Global => null;

   function Initial_Flow (Context : Body_Context) return Scalar_Flow
     with Global => null,
       Post => Initial_Flow'Result.Count = Context.Scalar_Names.Count
         and then Initial_Flow'Result.Path = Paths.Initial (Context.Dynamic_First /= 0 or Context.Procedure_Effects)
         and then (for all Index in Initial_Flow'Result.Values'Range =>
           Initial_Flow'Result.Values (Index) = Context.Scalar_Names.Items (Index).Bounds);
   function Initialization_Context
     (State : Parser_State; First, After : Literal_Position) return Body_Context
     with Global => null;

   type Caller_Role is (No_User_Calls, Main_Unit, Closed_Local, Package_Routine, Protected_Action);
   type Formal_Names is array (Positive range <>) of Packages.Name_Span;
   --  Construct this immutable view at body entry. Nested expressions and
   --  statement loops share the selected definition prefixes and formal names.
   type Function_Catalog (Formal_Count : Functions.Formal_Count) is record
      Role : Caller_Role;
      Allows_Protected_Calls : Boolean;
      Locals : Functions.Metadata;
      Library_Info : Packages.Metadata;
      Type_Names : Subtype_Environment;
      Formals : Formal_Names (1 .. Formal_Count);
   end record;
   No_Functions : constant Function_Catalog (0) :=
     (Formal_Count => 0, Role => No_User_Calls, Allows_Protected_Calls => False, Locals => Functions.Empty_Metadata,
      Library_Info => Packages.Empty_Metadata, Type_Names => Empty_Subtypes,
      Formals => (others => Packages.No_Name));

   function Valid_Function_Catalog (Text : String; Catalog : Function_Catalog) return Boolean is
     (Functions.Valid_Metadata (Text, Catalog.Locals) and then Valid_Subtypes (Text, Catalog.Type_Names)
      and then Catalog.Library_Info.Completed <= Catalog.Library_Info.Routine_Count)
     with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;

   function Main_Catalog
     (Frame : Parser_State; Library_Info : Packages.Metadata := Packages.Empty_Metadata) return Function_Catalog is
     ((Formal_Count => 0, Role => Main_Unit, Allows_Protected_Calls => True, Locals => Frame.Functions, Library_Info => Library_Info,
       Type_Names => Frame.Subtype_Names, Formals => (others => Packages.No_Name)))
     with Global => null;

   function Local_Catalog (Frame : Parser_State; Procedure_Body : Boolean) return Function_Catalog is
     (declare
        First : constant Functions.Formal_Count :=
          (if Procedure_Body then Frame.First_Procedure_Parameter else Frame.First_Parameter);
        Last : constant Functions.Formal_Count :=
          (if Procedure_Body then Frame.Procedures.Parameter_Count else Frame.Functions.Parameter_Count);
        Count : constant Functions.Formal_Count := (if First in 1 .. Last then Last - First + 1 else 0);
      begin (Formal_Count => Count, Role => Closed_Local, Allows_Protected_Calls => False, Locals => Frame.Functions,
        Library_Info => Packages.Empty_Metadata, Type_Names => Frame.Subtype_Names,
        Formals => (for I in 1 .. Count =>
          (if Procedure_Body then
             (Frame.Procedures.Parameters (First + I - 1).First, Frame.Procedures.Parameters (First + I - 1).After)
           else (Frame.Functions.Parameters (First + I - 1).First, Frame.Functions.Parameters (First + I - 1).After)))))
     with Global => null;

   function Package_Catalog
     (Frame : Parser_State; Info : Packages.Metadata; Item : Packages.Routine;
      Protected_Body : Boolean) return Function_Catalog is
     ((Formal_Count => Item.Count, Role => (if Protected_Body then Protected_Action else Package_Routine),
       Allows_Protected_Calls => not Protected_Body and then Item.Kind = Packages.Procedure_Routine,
       Locals => Functions.Empty_Metadata,
       Library_Info => Info, Type_Names => Frame.Subtype_Names,
       Formals => (for I in 1 .. Item.Count => Info.Parameters (Item.Formal_First + I - 1).Body_Name)))
     with Global => null,
       Pre => Item.Count = 0 or else (Item.Formal_First in 1 .. Info.Parameter_Count
         and then Item.Count <= Info.Parameter_Count - Item.Formal_First + 1);

   type Function_Origin is (No_Function, Local_Function, Library_Function);
   type Function_Head (Origin : Function_Origin := No_Function) is record
      After : Literal_Position;
      case Origin is
         when No_Function => null;
         when Local_Function => Local_Id : Functions.Function_Index;
         when Library_Function => Library_Id : Packages.Routine_Index;
      end case;
   end record;
   No_Function_Head : constant Function_Head := (No_Function, 0);

   function Valid_Function_Head (Catalog : Function_Catalog; Head : Function_Head) return Boolean is
     (case Head.Origin is
         when Local_Function => Catalog.Role in Main_Unit | Closed_Local
           and then Head.Local_Id <= Catalog.Locals.Count,
         when Library_Function => Catalog.Role in Main_Unit | Package_Routine
           and then Head.Library_Id <= Catalog.Library_Info.Completed
           and then Catalog.Library_Info.Routines (Head.Library_Id).Kind = Packages.Function_Routine,
         when No_Function => False);

   function Head_Hidden
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Name, Extra_Mask : Packages.Name_Span) return Boolean is
     (not Packages.Valid_Name (Text, Name)
      or else Packages.Same_Name (Text, Name, (Context.Mask_First, Context.Mask_After))
      or else Packages.Same_Name (Text, Name, Extra_Mask)
      or else Lookup_Name (Text, Context.Names, Name.First, Name.After) /= 0
      or else Scalar_Expressions.Lookup (Text, Context.Scalar_Names, Name.First, Name.After) /= 0
      or else Lookup_Boolean (Text, Context.Boolean_Names, Name.First, Name.After) /= 0
      or else Array_Bindings.Lookup (Text, Context.Array_Names, Name.First, Name.After) /= 0
      or else Array_Bindings.Lookup_Type (Text, Context.Array_Names.Types, Name.First, Name.After) /= 0
      or else Lookup_Subtype (Text, Catalog.Type_Names, Name.First, Name.After) /= 0
      or else (for some Formal of Catalog.Formals => Packages.Same_Name (Text, Name, Formal)))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog);

   function Resolve_Function
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Position : Literal_Position; Extra_Mask : Packages.Name_Span) return Function_Head
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1
         and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog),
       Post => (if Resolve_Function'Result.Origin = No_Function then Resolve_Function'Result.After = 0
         else Resolve_Function'Result.After in Position + 1 .. Text'Last + 1
           and then Valid_Function_Head (Catalog, Resolve_Function'Result));
   function Resolve_Function
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Position : Literal_Position; Extra_Mask : Packages.Name_Span) return Function_Head is
      Reference : constant Scalar_Expressions.Name_Reference :=
        Scalar_Expressions.Read_Reference (Text, Position);
      Name : constant Packages.Name_Span := (Reference.First, Reference.After);
      Qualifier : constant Packages.Name_Span := (Reference.Qualifier_First, Reference.Qualifier_After);
      Local : Functions.Function_Count;
      Library : Packages.Routine_Count_Type;
   begin
      if Reference.After = 0 or else Catalog.Role in No_User_Calls | Protected_Action then return No_Function_Head; end if;
      if Reference.Qualifier_First = 0 then
         if Head_Hidden (Text, Context, Catalog, Name, Extra_Mask) then return No_Function_Head; end if;
         if Catalog.Role in Main_Unit | Closed_Local then
            Local := Functions.Lookup (Text, Catalog.Locals, Name.First, Name.After);
            return (if Local = 0 then No_Function_Head else (Local_Function, Reference.After, Local));
         end if;
      elsif Catalog.Role /= Main_Unit or else not Packages.Same_Name
        (Text, Qualifier, (Catalog.Library_Info.Name_First, Catalog.Library_Info.Name_After))
        or else Head_Hidden (Text, Context, Catalog, Qualifier, Extra_Mask)
      then return No_Function_Head;
      end if;
      Library := Packages.Lookup_Routine (Text, Catalog.Library_Info, Name);
      if Library = 0 or else Library <= Catalog.Library_Info.Protected_Routine_Count
        or else Catalog.Library_Info.Routines (Library).Kind /= Packages.Function_Routine then
         return No_Function_Head;
      end if;
      return (Library_Function, Reference.After, Library);
   end Resolve_Function;

   type Protected_Reference is record
      Id : Packages.Routine_Count_Type := 0;
      After : Literal_Position := 0;
   end record;
   No_Protected_Reference : constant Protected_Reference := (others => 0);

   function Protected_Operation_At
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Position : Literal_Position; Kind : Packages.Routine_Kind) return Protected_Reference
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Function_Catalog (Text, Catalog),
       Post => (if Protected_Operation_At'Result.Id = 0 then
           Protected_Operation_At'Result = No_Protected_Reference
         else Catalog.Allows_Protected_Calls and then Catalog.Role in Main_Unit | Package_Routine
           and then Protected_Operation_At'Result.Id <= Catalog.Library_Info.Completed
           and then Protected_Operation_At'Result.Id <= Catalog.Library_Info.Protected_Routine_Count
           and then Catalog.Library_Info.Routines (Protected_Operation_At'Result.Id).Kind = Kind
           and then Protected_Operation_At'Result.After in Position + 1 .. Text'Last + 1)
   is
      Ref : Scalar_Expressions.Name_Reference;
      Prefix, Member : Packages.Name_Span;
   begin
      if not Catalog.Allows_Protected_Calls or else Catalog.Role not in Main_Unit | Package_Routine
        or else Catalog.Library_Info.Protected_Object = Packages.No_Name
      then return No_Protected_Reference; end if;
      Ref := Scalar_Expressions.Read_Reference (Text, Position);
      Prefix := (Ref.Qualifier_First, Ref.Qualifier_After);
      Member := (Ref.First, Ref.After);
      if Ref.After = 0 or else Head_Hidden (Text, Context, Catalog, Prefix, Packages.No_Name) then
         return No_Protected_Reference;
      elsif Catalog.Role = Main_Unit then
         if not Packages.Same_Name (Text, Prefix, (Catalog.Library_Info.Name_First, Catalog.Library_Info.Name_After))
           or else not Packages.Same_Name (Text, Member, Catalog.Library_Info.Protected_Object)
         then return No_Protected_Reference; end if;
         Member.First := Skip_At (Text, Take_Token (Text, Ref.After, Dot));
         Member.After := Name_After (Text, Member.First);
      elsif not Packages.Same_Name (Text, Prefix, Catalog.Library_Info.Protected_Object) then
         return No_Protected_Reference;
      end if;
      if Member.After <= Position then return No_Protected_Reference; end if;
      for I in 1 .. Packages.Routine_Count_Type'Min
        (Catalog.Library_Info.Completed, Catalog.Library_Info.Protected_Routine_Count)
      loop
         if Catalog.Library_Info.Routines (I).Kind = Kind
           and then Packages.Same_Name (Text, Member, Catalog.Library_Info.Routines (I).Spec_Name)
         then return (I, Member.After); end if;
      end loop;
      return No_Protected_Reference;
   end Protected_Operation_At;

   function Call_Function_Head
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Position : Literal_Position; Mask : Packages.Name_Span; Protected_Getter : Boolean)
      return Function_Head
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Function_Catalog (Text, Catalog),
       Post => (if Call_Function_Head'Result.Origin = No_Function then Call_Function_Head'Result.After = 0
         else Valid_Function_Head (Catalog, Call_Function_Head'Result)
           and then Call_Function_Head'Result.After in Position + 1 .. Text'Last + 1)
         and then (if not Protected_Getter then
           Call_Function_Head'Result = Resolve_Function (Text, Context, Catalog, Position, Mask))
   is
      Ref : Protected_Reference;
   begin
      if not Protected_Getter then return Resolve_Function (Text, Context, Catalog, Position, Mask); end if;
      Ref := Protected_Operation_At (Text, Context, Catalog, Position, Packages.Function_Routine);
      return (if Ref.Id = 0 then No_Function_Head else (Library_Function, Ref.After, Ref.Id));
   end Call_Function_Head;

   function Function_Signature (Catalog : Function_Catalog; Head : Function_Head) return Functions.Signature is
     (case Head.Origin is
        when No_Function => Functions.Empty_Signature,
        when Local_Function => Catalog.Locals.Items (Head.Local_Id),
        when Library_Function =>
          (declare Item : constant Packages.Routine := Catalog.Library_Info.Routines (Head.Library_Id);
           begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Formal_First, Item.Count,
                  Item.Result_Kind, Item.Result_Bounds)))
     with Global => null, Pre => Valid_Function_Head (Catalog, Head);

   function Input_Limit (Catalog : Function_Catalog; Head : Function_Head) return Functions.Formal_Count is
     (if Head.Origin = Local_Function then Catalog.Locals.Parameter_Count else Catalog.Library_Info.Parameter_Count)
     with Global => null, Pre => Valid_Function_Head (Catalog, Head);

   function Function_Input
     (Catalog : Function_Catalog; Head : Function_Head; Slot : Functions.Formal_Index) return Functions.Formal is
     (if Head.Origin = Local_Function then Catalog.Locals.Parameters (Slot) else
       (declare Item : constant Packages.Formal := Catalog.Library_Info.Parameters (Slot);
        begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Kind, Item.Bounds, 0)))
     with Global => null,
       Pre => Valid_Function_Head (Catalog, Head) and then Slot <= Input_Limit (Catalog, Head);

   function Library_Inputs_Valid
     (Catalog : Function_Catalog; First, Last : Functions.Formal_Index) return Boolean is
     (for all Index in First .. Last => Catalog.Library_Info.Parameters (Index).Mode = Procedures.Input)
     with Global => null, Pre => First <= Last and then Last <= Catalog.Library_Info.Parameter_Count;

   subtype Watched_Object is Scalar_Expressions.Watched_Object;
   No_Watched_Object : Watched_Object renames Scalar_Expressions.No_Watched_Object;

   function Valid_Read_Effect
     (Catalog : Function_Catalog; Watch : Watched_Object; Reads : Scalar_Expressions.Read_Effect)
      return Boolean is
     (Packages.Within (Reads.State_Reads, Catalog.Library_Info.State_Count)
      and then (if not Watch.Present then not Reads.Watched_Object)
      and then (if Catalog.Role in No_User_Calls | Closed_Local then
        Reads.State_Reads = Packages.Empty_State_Set
      else (declare State : constant Packages.State_Id :=
              Scalar_Expressions.Private_State_Of (Catalog.Library_Info, Watch);
            begin (if State /= 0 then Reads.Watched_Object = Reads.State_Reads (State)))))
     with Ghost => Static, Global => null;

   function Valid_Result_Reads
     (Catalog : Function_Catalog; Watch : Watched_Object; After : Literal_Position;
      Reads : Scalar_Expressions.Read_Effect) return Boolean is
     (Valid_Read_Effect (Catalog, Watch, Reads)
      and then (if After = 0 then Reads = Scalar_Expressions.No_Reads))
     with Ghost => Static, Global => null;

   function Model_Union_Reads
     (Catalog : Function_Catalog; Watch : Watched_Object; Left, Right : Scalar_Expressions.Read_Effect)
      return Scalar_Expressions.Read_Effect is (Scalar_Expressions.Union_Reads (Left, Right))
     with Ghost => Static, Global => null,
       Post => Model_Union_Reads'Result = Scalar_Expressions.Union_Reads (Left, Right)
         and then (if Valid_Read_Effect (Catalog, Watch, Left) and then Valid_Read_Effect (Catalog, Watch, Right)
                   then Valid_Read_Effect (Catalog, Watch, Model_Union_Reads'Result));

   function Binding_Read
     (Catalog : Function_Catalog; Watch : Watched_Object; Definition : Packages.Name_Span;
      Kind : Functions.Scalar_Kind; Qualified : Boolean) return Scalar_Expressions.Read_Effect is
     (if Catalog.Role in No_User_Calls | Closed_Local then
        (Scalar_Expressions.No_Reads with delta
           Watched_Object => not Qualified and then Watch = (True, Definition, Kind))
      else Scalar_Expressions.Object_Read (Catalog.Library_Info, Watch, Definition, Kind, Qualified))
     with Global => null,
       Post => (Static => Valid_Read_Effect (Catalog, Watch, Binding_Read'Result));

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



   function Valid_Read_Inputs
     (Text : String; Context : Body_Context; Facts : Scalar_Flow; Catalog : Function_Catalog) return Boolean is
     (Valid_Function_Catalog (Text, Catalog) and then (if Catalog.Role /= No_User_Calls then
       Valid_Context (Text, Context) and then Valid_Flow (Context, Facts)))
     with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;

   function Same_Read_Tables
     (Context : Body_Context; Catalog : Function_Catalog; Names : Scalar_Expressions.Environment;
      Arrays : Array_Bindings.Metadata; Elaborating : Boolean; Declaration_Count : Scalar_Expressions.Binding_Count)
      return Boolean is
     (Catalog.Role = No_User_Calls or else
       (Names = Context.Scalar_Names and then Arrays = Context.Array_Names
        and then Elaborating = Context.Elaborating and then Declaration_Count = Context.Declaration_Count))
     with Ghost => Static, Global => null;

   function Read_User_Call
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Expected_Kind : Functions.Scalar_Kind; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array; Protected_Getter : Boolean := False)
      return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After),
       Post => (Runtime => (if Read_User_Call'Result.After = 0 then Read_User_Call'Result = Scalar_Expressions.Invalid
         else Read_User_Call'Result.After in Position + 1 .. Text'Last + 1
           and then Read_User_Call'Result.Operands = 1 and then not Read_User_Call'Result.Static),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Read_User_Call'Result.After, Read_User_Call'Result.Reads)
           and then (if Read_User_Call'Result.After /= 0 then
             (declare Head : constant Function_Head := Call_Function_Head (Text, Context, Catalog, Position, Policy.Mask, Protected_Getter);
              begin Valid_Function_Head (Catalog, Head)
                and then Function_Signature (Catalog, Head).Result_Kind = Expected_Kind
                and then Read_User_Call'Result.Bounds = Function_Signature (Catalog, Head).Result_Bounds))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 11);

   --  A bindings-only read uses the empty flow. A body read selects the
   --  same binding as Reading_Names at this identity without copying its table.
   function Reads_Flow_Bounds
     (Item : Scalar_Expressions.Binding; Index : Scalar_Expressions.Binding_Index;
      Declaration_Count : Scalar_Expressions.Binding_Count) return Boolean is
     (Item.Mutable or else Index > Declaration_Count or else Item.Bounds.Lower < Item.Bounds.Upper);

   function Scalar_Binding_At
     (Names : Scalar_Expressions.Environment; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count; Index : Scalar_Expressions.Binding_Index)
      return Scalar_Expressions.Binding is
     (if Index <= Facts.Count and then Reads_Flow_Bounds (Names.Items (Index), Index, Declaration_Count)
      then (Names.Items (Index) with delta Bounds => Facts.Values (Index)) else Names.Items (Index));

   --  A leading sign applies to the first complete multiplying term. Both
   --  binary precedence levels associate to the left. The mask excludes a
   --  newly declared loop index from its own bounds.
   function Read_Integer_Expression
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0;
      Allow_Sign : Boolean := True;
      Arrays : Silver_Array_Bindings.Metadata := Silver_Array_Bindings.Empty_Metadata;
      Initials : Silver_Array_Bindings.Element_Array := Silver_Array_Bindings.Empty_Values;
      Elaborating : Boolean := False;
      Array_Reads : Scalar_Expressions.Array_Read_Mode := Scalar_Expressions.All_Elements;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Silver_Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Integer_Expression'Result.After = 0
         or else (Read_Integer_Expression'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Integer_Expression'Result.Operands > 0),
         Static => Valid_Result_Reads (Catalog, Watch, Read_Integer_Expression'Result.After, Read_Integer_Expression'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 20);

   function Read_Array_Atom
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position;
      Target : Array_Bindings.Binding_Index; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Facts : Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays)
         and then Target <= Arrays.Count,
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Array_Atom'Result.After = 0
         or else (Read_Array_Atom'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Array_Atom'Result.Operands > 0),
         Static => Valid_Result_Reads (Catalog, Watch, Read_Array_Atom'Result.After, Read_Array_Atom'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 15);
   function Read_Array_Atom
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position;
      Target : Array_Bindings.Binding_Index; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Facts : Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare Open_After : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis);
      begin
        (if Open_After = 0 or else Arrays.Items (Target).Boolean_Elements then Scalar_Expressions.Invalid
         else
           (declare Subscript : constant Scalar_Expressions.Expression_Result := Read_Integer_Expression
              (Text, Open_After, Names, Mask_First, Mask_After,
               Arrays => Arrays, Initials => Initials, Elaborating => Elaborating,
               Array_Reads => Scalar_Expressions.No_Elements, Facts => Facts,
               Declaration_Count => Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch);
                    Close_After : constant Literal_Position := Take_Token (Text, Subscript.After, Right_Parenthesis);
            begin
              (if Close_After <= Position
                 or else Subscript.Operands = Scalar_Expressions.Max_Operands
                 or else not Array_Bindings.Contains (Arrays.Items (Target), Subscript.Bounds)
               then Scalar_Expressions.Invalid
               else (Close_After,
                 Array_Bindings.Read_Bounds (Arrays, Initials, Elaborating, Target, Subscript.Bounds),
                 Subscript.Operands + 1, False, Subscript.Reads)))));

   function Read_Atom
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position;
      Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Atom'Result.After = 0
         or else (Read_Atom'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Atom'Result.Operands > 0),
         Static => Valid_Result_Reads (Catalog, Watch, Read_Atom'Result.After, Read_Atom'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 15);
   function Read_Atom
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position;
      Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
              Reference : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, First);
              After : constant Literal_Position := Reference.After;
              Head_Name : constant Packages.Name_Span :=
                (if Reference.Qualifier_First = 0 then (Reference.First, After)
                 else (Reference.Qualifier_First, Reference.Qualifier_After));
              Index : constant Scalar_Expressions.Binding_Count := Scalar_Expressions.Lookup
                (Text, Names, Reference.First, After,
                 Reference.Qualifier_First, Reference.Qualifier_After);
              Target : constant Array_Bindings.Binding_Count :=
                (if Reference.Qualifier_First = 0 then
                   Array_Bindings.Lookup (Text, Arrays, Reference.First, After) else 0);
      begin
        (if First = 0 or else First > Text'Last then Scalar_Expressions.Invalid
         else
           (declare Number : constant Silver_Scalar_Literals.Literal_Result :=
              Silver_Scalar_Literals.Read_Integer (Text, First);
            begin
              (if Number.After /= 0 then Scalar_Expressions.Literal_Result (Number, False)
               elsif After = 0 then Scalar_Expressions.Invalid
               elsif Packages.Same_Name (Text, (Mask_First, Mask_After), Head_Name)
                 or else Packages.Same_Name
                   (Text, (Exec_Context.Mask_First, Exec_Context.Mask_After), Head_Name)
               then Scalar_Expressions.Invalid
               --  A scoped scalar index hides an outer array of the same spelling.
               elsif Index /= 0 then
                 (After, Scalars.Normalize (Scalar_Binding_At (Names, Facts, Declaration_Count, Index).Bounds),
                  1, Names.Items (Index).Static, Binding_Read
                    (Catalog, Watch, (Names.Items (Index).First, Names.Items (Index).After),
                     Functions.Integer_Kind, Reference.Qualifier_First /= 0))
               elsif Catalog.Role /= No_User_Calls and then
                 (Reference.Qualifier_First /= 0 or else (Target = 0
                   and then Take_Token (Text, After, Apostrophe) = 0)) then
                 Read_User_Call (Text, Exec_Context, Position, Facts, Catalog, Functions.Integer_Kind,
                   ((Mask_First, Mask_After), Array_Reads, Watch), Initials)
               elsif Reference.Qualifier_First /= 0 then Scalar_Expressions.Invalid
               elsif Take_Token (Text, After, Apostrophe) /= 0 then
                 Scalar_Expressions.Read_Array_Attribute (Text, Position, Names, Arrays, Mask_First, Mask_After)
               elsif Target = 0 or else Array_Reads = Scalar_Expressions.No_Elements
                 or else (Array_Reads = Scalar_Expressions.Mutable_Elements and then not Arrays.Items (Target).Mutable)
               then Scalar_Expressions.Invalid
               else Read_Array_Atom
                 (Text, After, Names, Mask_First, Mask_After, Target,
                  Arrays, Initials, Elaborating, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)))));

   function Read_Group
     (Text : String; Position : Cursor; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Group'Result.After = 0
         or else (Read_Group'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Group'Result.Operands > 0),
         Static => Valid_Result_Reads (Catalog, Watch, Read_Group'Result.After, Read_Group'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 21);

   function Read_Primary
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Primary'Result.After = 0
         or else (Read_Primary'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Primary'Result.Operands > 0),
         Static => Valid_Result_Reads (Catalog, Watch, Read_Primary'Result.After, Read_Primary'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 16);
   function Read_Primary
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare Open_After : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis);
      begin
        (if Open_After = 0 then
           Read_Atom (Text, Position, Names, Mask_First, Mask_After,
                      Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)
         else Read_Group (Text, Open_After, Names, Mask_First, Mask_After,
                          Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)));

   function Read_Factor
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Factor'Result.After = 0
         or else (Read_Factor'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Factor'Result.Operands > 0),
         Static => Valid_Result_Reads (Catalog, Watch, Read_Factor'Result.After, Read_Factor'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 17);
   function Read_Factor
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
              After : constant Literal_Position := Name_After (Text, First);
      begin
        (if First /= 0 and then After > First and then Name_Is (Text, First, After, "abs") then
           Scalar_Expressions.Unary_Result (Read_Primary (Text, After, Names, Mask_First, Mask_After,
                                       Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch), 'a')
         else Read_Primary (Text, Position, Names, Mask_First, Mask_After,
                            Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)));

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
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Term'Result.After = 0
         or else (Read_Term'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Term'Result.Operands > 0),
         Static => Valid_Result_Reads (Catalog, Watch, Read_Term'Result.After, Read_Term'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 18);

   --  Both levels use one left fold. A delimiter returns the accumulator at
   --  its existing cursor. A consumed operator must yield a later valid RHS.
   function Fold_Step
     (Text : String; Value : Scalar_Expressions.Expression_Result; Level : Precedence;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context; Catalog : Function_Catalog; Watch : Watched_Object) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Fold_Step'Result.After = 0 or else Fold_Step'Result = Value
         or else (Fold_Step'Result.After in Value.After + 1 .. Text'Last + 1
           and then Fold_Step'Result.Operands >= Value.Operands),
         Static => (if Valid_Read_Effect (Catalog, Watch, Value.Reads) then
           Valid_Result_Reads (Catalog, Watch, Fold_Step'Result.After, Fold_Step'Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 16);
   function Fold_Step
     (Text : String; Value : Scalar_Expressions.Expression_Result; Level : Precedence;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context; Catalog : Function_Catalog; Watch : Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare Operator : constant Literal_Position := Skip_At (Text, Value.After);
              After : constant Literal_Position := Binary_After (Text, Operator, Level);
      begin
        (if Value.After = 0 then Scalar_Expressions.Invalid
         elsif After = 0 then Value
         else Scalar_Expressions.Binary_Result
           (Value,
            (if Level = Multiplying then Read_Factor
               (Text, After, Names, Mask_First, Mask_After,
                Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)
             else Read_Term
               (Text, After, Names, Mask_First, Mask_After,
                Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)),
            Lowercase (Text (Operator)))));

   function Tail_Model
     (Text : String; Value : Scalar_Expressions.Expression_Result; Level : Precedence;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Ghost => Static, Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Tail_Model'Result.After = 0
         or else (Tail_Model'Result.After in Value.After .. Text'Last + 1
           and then Tail_Model'Result.Operands >= Value.Operands),
         Static => (if Valid_Read_Effect (Catalog, Watch, Value.Reads) then
           Valid_Result_Reads (Catalog, Watch, Tail_Model'Result.After, Tail_Model'Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 17);
   function Tail_Model
     (Text : String; Value : Scalar_Expressions.Expression_Result; Level : Precedence;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare Next : constant Scalar_Expressions.Expression_Result := Fold_Step
        (Text, Value, Level, Names, Mask_First, Mask_After,
         Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
         Exec_Context, Catalog, Watch);
      begin
        (if Next.After <= Value.After then Next
         else Tail_Model (Text, Next, Level, Names, Mask_First, Mask_After,
                          Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)));

   function Read_Tail
     (Text : String; Value : Scalar_Expressions.Expression_Result; Level : Precedence;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Tail'Result.After = 0
           or else (Read_Tail'Result.After in Value.After .. Text'Last + 1
             and then Read_Tail'Result.Operands >= Value.Operands),
         Static => Read_Tail'Result = Tail_Model
           (Text, Value, Level, Names, Mask_First, Mask_After,
            Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)
           and then (if Valid_Read_Effect (Catalog, Watch, Value.Reads) then
           Valid_Result_Reads (Catalog, Watch, Read_Tail'Result.After, Read_Tail'Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 18);
   function Read_Tail
     (Text : String; Value : Scalar_Expressions.Expression_Result; Level : Precedence;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
      Current : Scalar_Expressions.Expression_Result := Value;
      Expected : constant Scalar_Expressions.Expression_Result := Tail_Model
        (Text, Value, Level, Names, Mask_First, Mask_After,
         Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)
        with Ghost => Static;
   begin
      loop
         pragma Loop_Invariant
           (Current.After in Value.After .. Text'Last + 1 and then Current.Operands >= Value.Operands);
         pragma Loop_Invariant (Static => Expected = Tail_Model
           (Text, Current, Level, Names, Mask_First, Mask_After,
            Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch));
         pragma Loop_Variant (Increases => Current.After);
         declare
            Next : constant Scalar_Expressions.Expression_Result := Fold_Step
              (Text, Current, Level, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
               Exec_Context, Catalog, Watch);
            --  A ghost call here exposes the recursive model's defining step
            --  at the current cursor to GNATprove.
            Tail : constant Scalar_Expressions.Expression_Result := Tail_Model
              (Text, Current, Level, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch) with Ghost => Static;
         begin
            pragma Assert (Static => Expected = Tail and then Tail =
              (if Next.After <= Current.After then Next
               else Tail_Model (Text, Next, Level, Names, Mask_First, Mask_After,
                                Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)));
            if Next.After <= Current.After then return Next; end if;
            Current := Next;
         end;
      end loop;
   end Read_Tail;

   function Group_Step
     (Text : String; Value : Scalar_Expressions.Expression_Result; Has_Outer : Boolean;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Group_Step'Result.After = 0
         or else (Group_Step'Result.After in Value.After + 1 .. Text'Last + 1
           and then Group_Step'Result.Operands >= Value.Operands),
         Static => (if Valid_Read_Effect (Catalog, Watch, Value.Reads) then
           Valid_Result_Reads (Catalog, Watch, Group_Step'Result.After, Group_Step'Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 15);
   function Group_Step
     (Text : String; Value : Scalar_Expressions.Expression_Result; Has_Outer : Boolean;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare Closed : constant Scalar_Expressions.Expression_Result := Scalar_Expressions.Close_Result (Text, Value);
      begin
        (if Value.After = 0 or else Closed.After = 0 then Scalar_Expressions.Invalid
         elsif not Has_Outer then Closed
         else
           --  The just-closed primary starts the enclosing group. Its term
           --  and sum may continue before the next matching closing token.
           (declare Term : constant Scalar_Expressions.Expression_Result := Read_Tail
              (Text, Closed, Multiplying, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch);
            begin (if Term.After = 0 then Scalar_Expressions.Invalid
                   else Read_Tail (Text, Term, Adding, Names, Mask_First, Mask_After,
                                   Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)))));

   function Group_Tail_Model
     (Text : String; Value : Scalar_Expressions.Expression_Result; Additional : Natural;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Ghost => Static, Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Group_Tail_Model'Result.After = 0
         or else (Group_Tail_Model'Result.After in Value.After + 1 .. Text'Last + 1
           and then Group_Tail_Model'Result.Operands >= Value.Operands),
         Static => (if Valid_Read_Effect (Catalog, Watch, Value.Reads) then
           Valid_Result_Reads (Catalog, Watch, Group_Tail_Model'Result.After, Group_Tail_Model'Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 16);
   function Group_Tail_Model
     (Text : String; Value : Scalar_Expressions.Expression_Result; Additional : Natural;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare Next : constant Scalar_Expressions.Expression_Result := Group_Step
        (Text, Value, Additional > 0, Names, Mask_First, Mask_After,
         Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch);
      begin (if Additional = 0 or else Next.After = 0 then Next
             else Group_Tail_Model (Text, Next, Additional - 1, Names, Mask_First, Mask_After,
                                    Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)));

   function Read_Closed_Groups
     (Text : String; Value : Scalar_Expressions.Expression_Result; Additional : Natural;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Value.After <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Closed_Groups'Result.After = 0
           or else (Read_Closed_Groups'Result.After in Value.After + 1 .. Text'Last + 1
             and then Read_Closed_Groups'Result.Operands >= Value.Operands),
         Static => Read_Closed_Groups'Result = Group_Tail_Model
           (Text, Value, Additional, Names, Mask_First, Mask_After,
            Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)
           and then (if Valid_Read_Effect (Catalog, Watch, Value.Reads) then
           Valid_Result_Reads (Catalog, Watch, Read_Closed_Groups'Result.After, Read_Closed_Groups'Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Value.After, Decreases => 17);
   function Read_Closed_Groups
     (Text : String; Value : Scalar_Expressions.Expression_Result; Additional : Natural;
      Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
      Current : Scalar_Expressions.Expression_Result := Value;
      Remaining : Natural := Additional;
      Expected : constant Scalar_Expressions.Expression_Result := Group_Tail_Model
        (Text, Value, Additional, Names, Mask_First, Mask_After,
         Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)
        with Ghost => Static;
   begin
      loop
         pragma Loop_Invariant
           (Current.After in Value.After .. Text'Last + 1 and then Current.Operands >= Value.Operands);
         pragma Loop_Invariant (Static => Expected = Group_Tail_Model
           (Text, Current, Remaining, Names, Mask_First, Mask_After,
            Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch));
         pragma Loop_Variant (Decreases => Remaining);
         declare
            Next : constant Scalar_Expressions.Expression_Result := Group_Step
              (Text, Current, Remaining > 0, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch);
            Tail : constant Scalar_Expressions.Expression_Result := Group_Tail_Model
              (Text, Current, Remaining, Names, Mask_First, Mask_After,
               Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch) with Ghost => Static;
         begin
            pragma Assert (Static => Expected = Tail and then Tail =
              (if Remaining = 0 or else Next.After = 0 then Next
               else Group_Tail_Model (Text, Next, Remaining - 1, Names, Mask_First, Mask_After,
                                      Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)));
            if Remaining = 0 or else Next.After = 0 then return Next; end if;
            Current := Next;
            Remaining := Remaining - 1;
         end;
      end loop;
   end Read_Closed_Groups;

   function Read_Group
     (Text : String; Position : Cursor; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare Opens : constant Scalar_Expressions.Opening_Run := Scalar_Expressions.Read_Openings (Text, Position);
              Inner : constant Scalar_Expressions.Expression_Result := Read_Integer_Expression
                (Text, Opens.Position, Names, Mask_First, Mask_After, True,
                 Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch);
      begin (if Inner.After = 0 then Scalar_Expressions.Invalid
             else Read_Closed_Groups (Text, Inner, Opens.Additional, Names, Mask_First, Mask_After,
                                      Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)));

   function Read_Term
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare Head : constant Scalar_Expressions.Expression_Result := Read_Factor
        (Text, Position, Names, Mask_First, Mask_After,
         Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch);
      begin (if Head.After = 0 then Scalar_Expressions.Invalid
             else Read_Tail (Text, Head, Multiplying, Names, Mask_First, Mask_After,
                             Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)));

   function Read_Signed_Term
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Allow_Sign : Boolean; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Scalar_Expressions.Valid_Environment (Text, Names)
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Names, Arrays, Elaborating, Declaration_Count)),
       Post => (Runtime => Read_Signed_Term'Result.After = 0
         or else (Read_Signed_Term'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Signed_Term'Result.Operands > 0),
         Static => Valid_Result_Reads (Catalog, Watch, Read_Signed_Term'Result.After, Read_Signed_Term'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 19);
   function Read_Signed_Term
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First, Mask_After : Literal_Position; Allow_Sign : Boolean; Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Array_Reads : Scalar_Expressions.Array_Read_Mode; Facts : Scalar_Flow;
      Declaration_Count : Scalar_Expressions.Binding_Count;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
      begin
        (if First = 0 or else First > Text'Last then Scalar_Expressions.Invalid
         elsif Text (First) not in '+' | '-' then Read_Term
           (Text, First, Names, Mask_First, Mask_After,
            Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)
         elsif not Allow_Sign then Scalar_Expressions.Invalid
         else
           (declare Start : constant Literal_Position := Skip_At (Text, First + 1);
                    Number : constant Silver_Scalar_Literals.Literal_Result :=
                      Silver_Scalar_Literals.Read_Integer (Text, Start);
            begin
              --  Only the directly negated numeral denotes Integer'First. A
              --  leading sign on a product or quotient applies to the whole term.
              (if Text (First) = '-' and then Number.After /= 0
                 and then Number.Value = Silver_Scalar_Literals.Max_Magnitude
                 and then Binary_After (Text, Skip_At (Text, Number.After), Multiplying) = 0
               then Scalar_Expressions.Literal_Result (Number, True)
               else Scalar_Expressions.Unary_Result (Read_Term
                 (Text, Start, Names, Mask_First, Mask_After,
                  Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch),
                 Text (First))))));

   function Read_Integer_Expression
     (Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment;
      Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0;
      Allow_Sign : Boolean := True;
      Arrays : Silver_Array_Bindings.Metadata := Silver_Array_Bindings.Empty_Metadata;
      Initials : Silver_Array_Bindings.Element_Array := Silver_Array_Bindings.Empty_Values;
      Elaborating : Boolean := False;
      Array_Reads : Scalar_Expressions.Array_Read_Mode := Scalar_Expressions.All_Elements;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (declare Head : constant Scalar_Expressions.Expression_Result := Read_Signed_Term
        (Text, Position, Names, Mask_First, Mask_After, Allow_Sign,
         Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch);
      begin (if Head.After = 0 then Scalar_Expressions.Invalid
             else Read_Tail (Text, Head, Adding, Names, Mask_First, Mask_After,
                             Arrays, Initials, Elaborating, Array_Reads, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)));

   --  A fixed String prefix is resolved before its suffix is interpreted.
   --  Endpoints use the full bounded Integer grammar, including admitted array
   --  reads; those reads retain their own non-nested subscript restriction.
   function Indexed_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment;
      Arrays : Array_Bindings.Metadata; Initials : Array_Bindings.Element_Array;
      Elaborating, Character_Element : Boolean; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Value_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Context_First <= Text'Last + 1
         and then Position <= Text'Last + 1 and then Valid_Names (Text, Names)
         and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count)
           and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names)),
       Post => (Runtime => Indexed_At'Result.Value_First <= Text'Last + 1
         and then Indexed_At'Result.Reference <= Names.Count
         and then (Indexed_At'Result.After = 0
           or else (Indexed_At'Result.After in Position + 1 .. Text'Last + 1
             and then Indexed_At'Result.Operands > 0
             and then (if Character_Element then
               Indexed_At'Result.Minimum_Length = 1
               and then Indexed_At'Result.Static_Length = 1
               and then not Indexed_At'Result.Dynamic_Seen
               and then Indexed_At'Result.First_Index = Scalars.Singleton (1)
               and then Indexed_At'Result.Last_Index = Scalars.Singleton (1)))),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Indexed_At'Result.After, Indexed_At'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 22);
   function Indexed_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment;
      Arrays : Array_Bindings.Metadata; Initials : Array_Bindings.Element_Array;
      Elaborating, Character_Element : Boolean; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Value_Result
   is
      First : constant Literal_Position := Skip_At (Text, Position);
      After : constant Literal_Position := Name_After (Text, First);
      Target : constant Binding_Count := Lookup_Name (Text, Names, First, After);
      Start : constant Literal_Position := Take_Token (Text, After, Left_Parenthesis);
      Low, High : Scalar_Expressions.Expression_Result;
      Following : Literal_Position;
      Minimum, Maximum : Scalars.Wide;
   begin
      if Target = 0 or else Names.Items (Target).Is_Character
        or else Names.Items (Target).Dynamic
        or else Scalar_Expressions.Lookup (Text, Scalar_Names, First, After) /= 0
        or else Start <= Position or else Group_Contains (Text, Start, Index_Range) = Character_Element
      then return Invalid_Value; end if;
      Low := Read_Integer_Expression
        (Text, Start, Scalar_Names, Arrays => Arrays, Initials => Initials, Elaborating => Elaborating,
         Facts => Facts, Declaration_Count => Declaration_Count,
               Mask_First => Policy.Mask.First, Mask_After => Policy.Mask.After, Array_Reads => Policy.Array_Reads,
               Exec_Context => Exec_Context, Catalog => Catalog, Watch => Policy.Watch);
      if Low.After = 0 or else Scalars.Is_Empty (Low.Bounds) then return Invalid_Value; end if;
      if Character_Element then
         Following := Take_Token (Text, Low.After, Right_Parenthesis);
         if Following <= Position or else Low.Operands = Max_Expression_Operands
           or else Low.Bounds.Lower < Names.Items (Target).First_Index
           or else Low.Bounds.Upper > Names.Items (Target).Last_Index
         then return Invalid_Value; end if;
         return (After => Following, Value_First => 0,
           Minimum_Length => 1, Static_Length => 1, Dynamic_Seen => False,
           Nonliteral_Seen => True, Empty_Value => False, Reference => Target,
           Operands => Low.Operands + 1,
           Reads => Low.Reads,
           First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (1));
      end if;
      Following := Take_Token (Text, Low.After, Range_Delimiter);
      if Following = 0 then return Invalid_Value; end if;
      High := Read_Integer_Expression
        (Text, Following, Scalar_Names,
         Arrays => Arrays, Initials => Initials, Elaborating => Elaborating,
         Facts => Facts, Declaration_Count => Declaration_Count,
               Mask_First => Policy.Mask.First, Mask_After => Policy.Mask.After, Array_Reads => Policy.Array_Reads,
               Exec_Context => Exec_Context, Catalog => Catalog, Watch => Policy.Watch);
      Following := Take_Token (Text, High.After, Right_Parenthesis);
      if Following <= Position or else Scalars.Is_Empty (High.Bounds)
        or else Low.Operands + High.Operands >= Max_Expression_Operands
        --  The pinned native array-equality expansion subtracts the actual
        --  endpoints in Integer. Keep every inverted span representable too.
        or else Scalars.Wide (Low.Bounds.Upper) - Scalars.Wide (High.Bounds.Lower)
          > Scalars.Maximum
        or else ((not Low.Static or else not High.Static)
          and then Guarded_At (Text, Context_First, Position, 0, False, False))
        or else (Low.Bounds.Lower <= High.Bounds.Upper
          and then (Low.Bounds.Lower < Names.Items (Target).First_Index
            or else High.Bounds.Upper > Names.Items (Target).Last_Index))
      then return Invalid_Value; end if;
      Minimum := Scalars.Wide'Max
        (0, (Scalars.Wide (High.Bounds.Lower) - Scalars.Wide (Low.Bounds.Upper)) + 1);
      Maximum := Scalars.Wide'Max
        (0, (Scalars.Wide (High.Bounds.Upper) - Scalars.Wide (Low.Bounds.Lower)) + 1);
      if Maximum > Scalars.Wide (Max_Source_Length) then return Invalid_Value; end if;
      return (After => Following, Value_First => 0,
        Minimum_Length => Capacity_Value (Minimum), Static_Length => Capacity_Value (Maximum),
        Dynamic_Seen => False, Nonliteral_Seen => True, Empty_Value => False,
        Reference => Target, Operands => (Low.Operands + High.Operands) + 1,
        Reads => Scalar_Expressions.Union_Reads (Low.Reads, High.Reads),
        First_Index => Low.Bounds, Last_Index => High.Bounds);
   end Indexed_At;

   function Character_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Value_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Names (Text, Names)
         and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count)
           and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names)),
       Post => (Runtime => Character_At'Result.Value_First <= Text'Last + 1
         and then Character_At'Result.Reference <= Names.Count
         and then (Character_At'Result.After = 0
           or else (Character_At'Result.After in Position + 1 .. Text'Last + 1
             and then Character_At'Result.Minimum_Length = 1
             and then Character_At'Result.Static_Length = 1
             and then not Character_At'Result.Dynamic_Seen
             and then Character_At'Result.First_Index = Scalars.Singleton (1)
             and then Character_At'Result.Last_Index = Scalars.Singleton (1))),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Character_At'Result.After, Character_At'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 23);
   function Character_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Value_Result
   is
      First : constant Literal_Position := Skip_At (Text, Position);
      Quoted : constant Literal_Position := Character_Literal_After (Text, First);
      After : constant Literal_Position := Name_After (Text, First);
      Target : constant Binding_Count := Lookup_Name (Text, Names, First, After);
      Open_After : constant Literal_Position := Take_Token (Text, First, Left_Parenthesis);
      Value : Value_Result;
   begin
      if Open_After /= 0 then
         Value := Character_At (Text, Open_After, Names, Scalar_Names, Arrays, Initials, Elaborating,
           Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy);
         Value.After := Take_Token (Text, Value.After, Right_Parenthesis);
         if Value.After = 0 then Value.Reads := Scalar_Expressions.No_Reads; end if;
         return Value;
      elsif Quoted /= 0 then
         return (After => Quoted, Value_First => 0,
           Minimum_Length => 1, Static_Length => 1, Dynamic_Seen => False,
           Nonliteral_Seen => False, Empty_Value => False, Reference => 0, Operands => 1,
           Reads => Scalar_Expressions.No_Reads,
           First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (1));
      elsif Target /= 0 and then Names.Items (Target).Is_Character
        and then Scalar_Expressions.Lookup (Text, Scalar_Names, First, After) = 0
      then
         return (After => After, Value_First => 0,
           Minimum_Length => 1, Static_Length => 1, Dynamic_Seen => False,
           Nonliteral_Seen => True, Empty_Value => False, Reference => Target, Operands => 1,
           Reads => Scalar_Expressions.No_Reads,
           First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (1));
      else
         return Indexed_At (Text, Position, Names, Scalar_Names, Arrays, Initials,
           Elaborating, True, 1, Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy);
      end if;
   end Character_At;

   subtype Concatenation_Count is Natural range 0 .. Max_Concatenations;

   --  This independent lexical budget ignores literal bytes and comments.
   --  Consume identifiers whole so N1E+1 cannot hide an operator in an exponent.
   --  Body parsing still establishes syntax.
   function Work_Tail
     (Text : String; Position : Literal_Position; Remaining : Concatenation_Count)
      return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position);
   function Work_Tail
     (Text : String; Position : Literal_Position; Remaining : Concatenation_Count)
      return Boolean is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
              Quoted : constant Value_Result := Literal_At (Text, First);
              After_Name : constant Literal_Position := Name_After (Text, First);
              Number : constant Silver_Scalar_Literals.Literal_Result :=
                Silver_Scalar_Literals.Read_Integer (Text, First);
      begin
        (if First = 0 then False
         elsif First > Text'Last then True
         elsif Character_Literal_After (Text, First) /= 0 then
           Work_Tail (Text, Character_Literal_After (Text, First), Remaining)
         elsif Text (First) = Character'Val (34) then
           Quoted.After /= 0 and then Work_Tail (Text, Quoted.After, Remaining)
         elsif After_Name /= 0 then
           (if Name_Is (Text, First, After_Name, "mod") or else Name_Is (Text, First, After_Name, "rem")
              or else Name_Is (Text, First, After_Name, "abs")
            then Remaining /= 0 and then Work_Tail (Text, After_Name, Remaining - 1)
            else Work_Tail (Text, After_Name, Remaining))
         elsif Number.After /= 0 then Work_Tail (Text, Number.After, Remaining)
         elsif Text (First) = '/' and then First < Text'Last and then Text (First + 1) = '=' then
           Work_Tail (Text, First + 2, Remaining)
         elsif Text (First) in '&' | '+' | '-' | '*' | '/' then
           Remaining /= 0 and then Work_Tail (Text, First + 1, Remaining - 1)
         else Work_Tail (Text, First + 1, Remaining)));

   function Within_Work_Budget (Text : String) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length,
       Post => (Static => Within_Work_Budget'Result = Work_Tail (Text, 1, Max_Concatenations));
   function Within_Work_Budget (Text : String) return Boolean is
      Position : Cursor := 1;
      Remaining : Concatenation_Count := Max_Concatenations;
   begin
      loop
         pragma Loop_Invariant (Position <= Text'Last + 1);
         pragma Loop_Invariant (Static => Work_Tail (Text, 1, Max_Concatenations)
           = Work_Tail (Text, Position, Remaining));
         pragma Loop_Variant (Increases => Position);
         declare
            First : constant Literal_Position := Skip_At (Text, Position);
            Quoted : constant Value_Result := Literal_At (Text, First);
            After_Name : constant Literal_Position := Name_After (Text, First);
            Number : constant Silver_Scalar_Literals.Literal_Result :=
              Silver_Scalar_Literals.Read_Integer (Text, First);
            Current_Tail : constant Boolean := Work_Tail (Text, Position, Remaining)
              with Ghost => Static;
         begin
            pragma Assert
              (Static => Work_Tail (Text, 1, Max_Concatenations) = Current_Tail);
            pragma Assert
              (Static => Current_Tail =
                (if First = 0 then False
                 elsif First > Text'Last then True
                 elsif Character_Literal_After (Text, First) /= 0 then
                   Work_Tail (Text, Character_Literal_After (Text, First), Remaining)
                 elsif Text (First) = Character'Val (34) then
                   Quoted.After /= 0 and then Work_Tail (Text, Quoted.After, Remaining)
                 elsif After_Name /= 0 then
                   (if Name_Is (Text, First, After_Name, "mod")
                     or else Name_Is (Text, First, After_Name, "rem")
                     or else Name_Is (Text, First, After_Name, "abs")
                    then Remaining /= 0 and then Work_Tail (Text, After_Name, Remaining - 1)
                    else Work_Tail (Text, After_Name, Remaining))
                 elsif Number.After /= 0 then Work_Tail (Text, Number.After, Remaining)
                 elsif Text (First) = '/' and then First < Text'Last and then Text (First + 1) = '=' then
                   Work_Tail (Text, First + 2, Remaining)
                 elsif Text (First) in '&' | '+' | '-' | '*' | '/' then
                   Remaining /= 0 and then Work_Tail (Text, First + 1, Remaining - 1)
                 else Work_Tail (Text, First + 1, Remaining)));
            if First = 0 then return False; end if;
            if First > Text'Last then return True; end if;
            if Character_Literal_After (Text, First) /= 0 then
               Position := Character_Literal_After (Text, First);
            elsif Text (First) = Character'Val (34) then
               if Quoted.After = 0 then return False; end if;
               Position := Quoted.After;
               pragma Assert
                 (Static => Current_Tail = Work_Tail (Text, Position, Remaining));
            elsif After_Name /= 0 then
               if Name_Is (Text, First, After_Name, "mod") or else Name_Is (Text, First, After_Name, "rem")
                 or else Name_Is (Text, First, After_Name, "abs")
               then
                  if Remaining = 0 then return False; end if;
                  pragma Assert
                    (Static => Current_Tail = Work_Tail (Text, After_Name, Remaining - 1));
                  Remaining := Remaining - 1;
               end if;
               Position := After_Name;
               pragma Assert
                 (Static => Current_Tail = Work_Tail (Text, Position, Remaining));
            elsif Number.After /= 0 then
               Position := Number.After;
               pragma Assert
                 (Static => Current_Tail = Work_Tail (Text, Position, Remaining));
            elsif Text (First) = '/' and then First < Text'Last and then Text (First + 1) = '=' then
               Position := First + 2;
               pragma Assert
                 (Static => Current_Tail = Work_Tail (Text, Position, Remaining));
            elsif Text (First) in '&' | '+' | '-' | '*' | '/' then
               if Remaining = 0 then return False; end if;
               Position := First + 1;
               Remaining := Remaining - 1;
               pragma Assert
                 (Static => Current_Tail = Work_Tail (Text, Position, Remaining));
            else
               Position := First + 1;
               pragma Assert
                 (Static => Current_Tail = Work_Tail (Text, Position, Remaining));
            end if;
            pragma Assert
              (Static => Current_Tail = Work_Tail (Text, Position, Remaining));
            pragma Assert
              (Static => Work_Tail (Text, 1, Max_Concatenations)
                = Work_Tail (Text, Position, Remaining));
         end;
      end loop;
   end Within_Work_Budget;

   function Image_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment; Integer_Hidden : Boolean;
      Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Value_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Names (Text, Names)
         and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count)
           and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names)),
       Post => (Runtime => Image_At'Result.Value_First = 0
         and then Image_At'Result.Reference = 0
         and then (Image_At'Result.After = 0
           or else Image_At'Result.After in Position + 1 .. Text'Last + 1),
         Static => (if Image_At'Result.After /= 0 then Image_At'Result.Operands = 1)
           and then Valid_Result_Reads (Catalog, Policy.Watch, Image_At'Result.After, Image_At'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 22);
   function Image_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment; Integer_Hidden : Boolean;
      Arrays : Array_Bindings.Metadata;
      Initials : Array_Bindings.Element_Array; Elaborating : Boolean;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Value_Result is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
              Type_After : constant Literal_Position := Take_Token (Text, First, Integer_Name);
              Attribute_First : constant Literal_Position :=
                Skip_At (Text, Take_Token (Text, Type_After, Apostrophe));
              Attribute_After : constant Literal_Position := Name_After (Text, Attribute_First);
              Start : constant Literal_Position := Take_Token (Text, Attribute_After, Left_Parenthesis);
      begin
        (if Integer_Hidden or else Type_After = 0
           or else Lookup_Name (Text, Names, First, Type_After) /= 0
           or else Scalar_Expressions.Lookup (Text, Scalar_Names, First, Type_After) /= 0
           or else Array_Bindings.Lookup (Text, Arrays, First, Type_After) /= 0
           or else Array_Bindings.Lookup_Type (Text, Arrays.Types, First, Type_After) /= 0
           or else Attribute_First = 0 or else Attribute_After <= Attribute_First
           or else not Name_Is (Text, Attribute_First, Attribute_After, "image")
           or else Start <= Position
         then Invalid_Value
         else
           (declare Value : constant Scalar_Expressions.Expression_Result := Read_Integer_Expression
              (Text, Start, Scalar_Names, Arrays => Arrays, Initials => Initials, Elaborating => Elaborating,
               Facts => Facts, Declaration_Count => Declaration_Count,
               Mask_First => Policy.Mask.First, Mask_After => Policy.Mask.After, Array_Reads => Policy.Array_Reads,
               Exec_Context => Exec_Context, Catalog => Catalog, Watch => Policy.Watch);
                    Following : constant Literal_Position := Take_Token (Text, Value.After, Right_Parenthesis);
            begin (if Following <= Position then Invalid_Value
              else (After => Following, Value_First => 0,
                Minimum_Length => Image_Lengths.Minimum_Length (Value.Bounds),
                Static_Length => Image_Lengths.Maximum_Length (Value.Bounds),
                Dynamic_Seen => False, Nonliteral_Seen => True,
                Empty_Value => Scalars.Is_Empty (Value.Bounds), Reference => 0, Operands => 1,
                Reads => Value.Reads,
                First_Index => Scalars.Singleton (1),
                Last_Index => (Scalars.Value (Image_Lengths.Minimum_Length (Value.Bounds)),
                               Scalars.Value (Image_Lengths.Maximum_Length (Value.Bounds))))))));

   function Value_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;
      Integer_Hidden : Boolean := False;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Value_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Context_First <= Text'Last + 1
         and then Position <= Text'Last + 1 and then Valid_Names (Text, Names)
         and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count)
           and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names)),
       Post => (Runtime => Value_At'Result.Value_First <= Text'Last + 1
         and then Value_At'Result.Reference <= Names.Count
         and then (Value_At'Result.After = 0
           or else Value_At'Result.After in Position + 1 .. Text'Last + 1),
         Static => (if Value_At'Result.After /= 0 then Value_At'Result.Operands > 0)
           and then Valid_Result_Reads (Catalog, Policy.Watch, Value_At'Result.After, Value_At'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 24);
   function Value_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;
      Integer_Hidden : Boolean := False;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Value_Result is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
              Quoted : constant Value_Result := Literal_At (Text, First);
              After : constant Literal_Position := Name_After (Text, First);
              Index : constant Binding_Count := Lookup_Name (Text, Names, First, After);
      begin
        (if Quoted.After /= 0 then Quoted
         elsif Index /= 0 and then not Names.Items (Index).Is_Character
           and then Take_Token (Text, After, Left_Parenthesis) /= 0 then
           Indexed_At (Text, Position, Names, Scalar_Names, Arrays, Initials, Elaborating, False, Context_First,
                       Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy)
         elsif Index /= 0 and then not Names.Items (Index).Is_Character
           and then Scalar_Expressions.Lookup (Text, Scalar_Names, First, After) = 0 then
           (After => After, Value_First => Names.Items (Index).Value_First,
            Minimum_Length => Names.Items (Index).Static_Length,
            Static_Length => Names.Items (Index).Static_Length,
            Dynamic_Seen => Names.Items (Index).Dynamic, Nonliteral_Seen => True,
            Empty_Value => False, Reference => Index, Operands => 1,
            Reads => Scalar_Expressions.No_Reads,
            First_Index => Scalars.Singleton (Names.Items (Index).First_Index),
            Last_Index => (if Names.Items (Index).Dynamic then (0, Max_Source_Length)
                           else Scalars.Singleton (Names.Items (Index).Last_Index)))
         else Image_At (Text, Position, Names, Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating,
           Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy)));

   subtype Operand_Count is Natural range 0 .. Max_Expression_Operands;
   type Expression_Result is record
      After : Literal_Position;
      Minimum_Length, Static_Length : Capacity_Value;
      Dynamic_Count : Operand_Count;
      Named_Seen, Empty_Value : Boolean;
      First_Index, Last_Index : Scalars.Interval;
      Reads : Scalar_Expressions.Read_Effect;
   end record;
   Invalid_Expression : constant Expression_Result :=
     (After => 0, Minimum_Length => 0, Static_Length => 0, Dynamic_Count => 0, Named_Seen => False, Empty_Value => False,
      Reads => Scalar_Expressions.No_Reads,
      First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (0));

   --  Parentheses need no stored syntax tree: grouping affects neither affine
   --  lengths nor concatenation order. The depth and operand expectation enforce
   --  the ordinary recursive grammar, while the loop remains source-bounded.
   type Expression_State is record
      Position : Literal_Position;
      Minimum_Length, Static_Length : Capacity_Value;
      Dynamic_Count, Operands : Operand_Count;
      Depth : Literal_Position;
      Named_Seen, Need_Operand, Complete, Empty_Value : Boolean;
      First_Index, Last_Index : Scalars.Interval;
      Reads : Scalar_Expressions.Read_Effect;
   end record;
   Invalid_Expression_State : constant Expression_State :=
     (Position => 0, Minimum_Length => 0, Static_Length => 0, Dynamic_Count => 0,
      Operands => 0, Depth => 0, Named_Seen => False,
      Need_Operand => True, Complete => False, Empty_Value => False,
            Reads => Scalar_Expressions.No_Reads,
            First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (0));

   function Valid_Expression_State
     (Text : String; State : Expression_State) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;
   function Valid_Expression_State
     (Text : String; State : Expression_State) return Boolean is
     (State.Position <= Text'Last + 1
      and then State.Dynamic_Count <= State.Operands
      and then (State.Position = 0 or else State.Depth < State.Position));

   function Concatenated_First
     (Left : Expression_State; Right : Value_Result) return Scalars.Interval is
     (if Left.Operands = 0
         or else (Left.Static_Length = 0 and then Left.Dynamic_Count = 0)
      then Right.First_Index
      elsif Left.Minimum_Length > 0 then Left.First_Index
      else Scalars.Join (Left.First_Index, Right.First_Index));

   function Concatenated_Last
     (Left : Expression_State; Right : Value_Result) return Scalars.Interval
   is
      First : constant Scalars.Interval := Concatenated_First (Left, Right);
      Minimum : constant Scalars.Wide :=
        Scalars.Wide (Left.Minimum_Length) + Scalars.Wide (Right.Minimum_Length);
      Maximum : constant Scalars.Wide :=
        (Scalars.Wide (Left.Static_Length) + Scalars.Wide (Right.Static_Length))
          + (Scalars.Wide (Left.Dynamic_Count) + (if Right.Dynamic_Seen then 1 else 0))
            * Scalars.Wide (Max_Source_Length);
      Low : constant Scalars.Wide := (Scalars.Wide (First.Lower) + Minimum) - 1;
      High : constant Scalars.Wide := (Scalars.Wide (First.Upper) + Maximum) - 1;
      Result : Scalars.Interval;
   begin
      --  Null concatenation returns its right operand, including arbitrary
      --  null upper bounds. No canonical lower-minus-one normalization applies.
      if Left.Operands = 0
        or else (Left.Static_Length = 0 and then Left.Dynamic_Count = 0)
      then return Right.Last_Index; end if;
      if Scalars.Is_Empty (First)
        or else Low < Scalars.Minimum or else Low > Scalars.Maximum
        or else High < Scalars.Minimum or else High > Scalars.Maximum
      then return Scalars.Empty; end if;
      Result := (Scalars.Value (Low), Scalars.Value (High));
      if Minimum = 0 then Result := Scalars.Join (Result, Right.Last_Index); end if;
      return Result;
   end Concatenated_Last;

   function Expression_Step
     (Text : String; Names : Binding_Environment; State : Expression_State;
      Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;
      Integer_Hidden : Boolean := False;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Expression_State
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Context_First <= Text'Last + 1
         and then Valid_Names (Text, Names)
         and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names)
         and then Array_Bindings.Valid_Metadata (Text, Arrays)
         and then Valid_Expression_State (Text, State),
         Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count)
           and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names)),
       Post => (Runtime => Valid_Expression_State (Text, Expression_Step'Result)
         and then (Expression_Step'Result.Position = 0
           or else Expression_Step'Result.Complete
           or else Expression_Step'Result.Position > State.Position),
         Static => (if Valid_Read_Effect (Catalog, Policy.Watch, State.Reads) then
           Valid_Result_Reads (Catalog, Policy.Watch, Expression_Step'Result.Position, Expression_Step'Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position, Decreases => 25);
   function Expression_Step
     (Text : String; Names : Binding_Environment; State : Expression_State;
      Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;
      Integer_Hidden : Boolean := False;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Expression_State is
     (declare Open_After : constant Literal_Position :=
                Take_Token (Text, State.Position, Left_Parenthesis);
              Atom : constant Value_Result :=
                (if State.Position = 0 or else State.Complete or else not State.Need_Operand or else Open_After /= 0
                 then Invalid_Value else Value_At
                   (Text, State.Position, Names, Scalar_Names, Integer_Hidden,
                    Arrays, Initials, Elaborating, Context_First,
                    Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy));
              Join_After : constant Literal_Position :=
                Take_Token (Text, State.Position, Ampersand);
              Close_After : constant Literal_Position :=
                Take_Token (Text, State.Position, Right_Parenthesis);
      begin
        (if State.Position = 0 then Invalid_Expression_State
         elsif State.Complete then State
         elsif State.Need_Operand then
           (if Open_After /= 0 then
              (State with delta Position => Open_After, Depth => State.Depth + 1)
            elsif Atom.After = 0 or else Atom.Operands > Max_Expression_Operands - State.Operands
              or else (Elaborating and then State.Dynamic_Count = 0 and then not Atom.Dynamic_Seen
                and then (Scalars.Is_Empty (Concatenated_First (State, Atom))
                  or else Scalars.Is_Empty (Concatenated_Last (State, Atom))))
              or else Atom.Static_Length > Max_Source_Length - State.Static_Length
              or else Atom.Minimum_Length > Max_Source_Length - State.Minimum_Length
            then Invalid_Expression_State
            else (State with delta Position => Atom.After,
              Minimum_Length => State.Minimum_Length + Atom.Minimum_Length,
              Static_Length => State.Static_Length + Atom.Static_Length,
              Dynamic_Count => State.Dynamic_Count + (if Atom.Dynamic_Seen then 1 else 0),
              Operands => State.Operands + Atom.Operands,
              Reads => Scalar_Expressions.Union_Reads (State.Reads, Atom.Reads),
              First_Index => (if Elaborating and then State.Dynamic_Count = 0 and then not Atom.Dynamic_Seen
                then Concatenated_First (State, Atom) else Scalars.Singleton (1)),
              Last_Index => (if Elaborating and then State.Dynamic_Count = 0 and then not Atom.Dynamic_Seen
                then Concatenated_Last (State, Atom) else Scalars.Singleton (0)),
              Named_Seen => State.Named_Seen or else Atom.Nonliteral_Seen,
              Empty_Value => State.Empty_Value or else Atom.Empty_Value,
              Need_Operand => False))
         elsif Join_After /= 0 then
           (State with delta Position => Join_After, Need_Operand => True)
         elsif Close_After /= 0 and then State.Depth /= 0 then
           (State with delta Position => Close_After, Depth => State.Depth - 1)
         elsif State.Depth = 0 then (State with delta Complete => True)
         else Invalid_Expression_State));

   function Expression_Tail
     (Text : String; Names : Binding_Environment; State : Expression_State;
      Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;
      Integer_Hidden : Boolean := False;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Expression_Result
     with Ghost => Static, Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Context_First <= Text'Last + 1
         and then Valid_Names (Text, Names)
         and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names)
         and then Array_Bindings.Valid_Metadata (Text, Arrays)
         and then Valid_Expression_State (Text, State),
         Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count)
           and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names)),
       Post => (Runtime => Expression_Tail'Result.After = 0
         or else Expression_Tail'Result.After in State.Position .. Text'Last + 1,
         Static => (if State.Position = 0 then Expression_Tail'Result = Invalid_Expression
           elsif State.Complete then Expression_Tail'Result =
             (After => State.Position, Minimum_Length => State.Minimum_Length, Static_Length => State.Static_Length,
              Dynamic_Count => State.Dynamic_Count, Named_Seen => State.Named_Seen, Empty_Value => State.Empty_Value,
              Reads => State.Reads, First_Index => State.First_Index, Last_Index => State.Last_Index))
           and then (if Valid_Read_Effect (Catalog, Policy.Watch, State.Reads) then
             Valid_Result_Reads (Catalog, Policy.Watch, Expression_Tail'Result.After, Expression_Tail'Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position, Decreases => 26);
   function Expression_Tail
     (Text : String; Names : Binding_Environment; State : Expression_State;
      Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;
      Integer_Hidden : Boolean := False;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Expression_Result is
     (if State.Position = 0 then Invalid_Expression
      elsif State.Complete then
        (After => State.Position, Minimum_Length => State.Minimum_Length, Static_Length => State.Static_Length,
         Dynamic_Count => State.Dynamic_Count, Named_Seen => State.Named_Seen, Empty_Value => State.Empty_Value,
         Reads => State.Reads,
         First_Index => State.First_Index, Last_Index => State.Last_Index)
      else
        (declare Next : constant Expression_State := Expression_Step (Text, Names, State, Scalar_Names, Integer_Hidden,
         Arrays, Initials, Elaborating, Context_First,
                                                                      Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy);
         begin
           (if Next.Position = 0 then Invalid_Expression
            elsif Next.Complete then
              (After => Next.Position, Minimum_Length => Next.Minimum_Length, Static_Length => Next.Static_Length,
               Dynamic_Count => Next.Dynamic_Count, Named_Seen => Next.Named_Seen, Empty_Value => Next.Empty_Value,
               Reads => Next.Reads,
               First_Index => Next.First_Index, Last_Index => Next.Last_Index)
            else Expression_Tail (Text, Names, Next, Scalar_Names, Integer_Hidden,
             Arrays, Initials, Elaborating, Context_First,
                                  Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy))));

   function Expression_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;
      Integer_Hidden : Boolean := False;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Expression_Result
     with Global => null,
       Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Context_First <= Text'Last + 1
         and then Position <= Text'Last + 1 and then Valid_Names (Text, Names)
         and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
         Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count)
           and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names)),
       Post => (Static => (Expression_At'Result.After = 0
         or else Expression_At'Result.After in Position + 1 .. Text'Last + 1)
         and then (Expression_At'Result = Expression_Tail (Text, Names,
           (Position => Position, Minimum_Length => 0, Static_Length => 0, Dynamic_Count => 0,
            Operands => 0, Depth => 0, Named_Seen => False,
            Need_Operand => True, Complete => False, Empty_Value => False,
            Reads => Scalar_Expressions.No_Reads,
            First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (0)), Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating, Context_First,
             Facts, Declaration_Count,
            Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy))
           and then Valid_Result_Reads (Catalog, Policy.Watch, Expression_At'Result.After, Expression_At'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 27);
   function Expression_At
     (Text : String; Position : Literal_Position; Names : Binding_Environment;
      Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;
      Integer_Hidden : Boolean := False;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Elaborating : Boolean := False; Context_First : Cursor := 1;
      Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0;
      Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions;
      Policy : Input_Policy := Ordinary_Input)
      return Expression_Result is
      State : Expression_State :=
        (Position => Position, Minimum_Length => 0, Static_Length => 0, Dynamic_Count => 0,
         Operands => 0, Depth => 0, Named_Seen => False,
         Need_Operand => True, Complete => False, Empty_Value => False,
            Reads => Scalar_Expressions.No_Reads,
            First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (0));
      Expected : constant Expression_Result := Expression_Tail
        (Text, Names, State, Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating,
         Context_First, Facts, Declaration_Count, Exec_Context, Catalog, Policy) with Ghost => Static;
   begin
      while State.Position /= 0 and then not State.Complete loop
         pragma Loop_Invariant (Valid_Expression_State (Text, State));
         pragma Loop_Invariant (State.Position >= Position);
         pragma Loop_Invariant
           (if not State.Need_Operand then State.Position > Position);
         pragma Loop_Invariant
           (if State.Complete then not State.Need_Operand);
         pragma Loop_Invariant (Static => Expected = Expression_Tail
           (Text, Names, State, Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating,
            Context_First, Facts, Declaration_Count, Exec_Context, Catalog, Policy));
         pragma Loop_Variant (Increases => State.Position);
         declare
            Tail : constant Expression_Result := Expression_Tail
              (Text, Names, State, Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating,
               Context_First, Facts, Declaration_Count, Exec_Context, Catalog, Policy) with Ghost => Static;
            Next : constant Expression_State := Expression_Step
              (Text, Names, State, Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating,
               Context_First, Facts, Declaration_Count, Exec_Context, Catalog, Policy) with Ghost => Static;
         begin
            pragma Assert (Static => Expected = Tail);
            pragma Assert (Static => (if Next.Position = 0 then Tail = Invalid_Expression
              elsif Next.Complete then Tail =
                (After => Next.Position, Minimum_Length => Next.Minimum_Length, Static_Length => Next.Static_Length,
                 Dynamic_Count => Next.Dynamic_Count, Named_Seen => Next.Named_Seen, Empty_Value => Next.Empty_Value,
                 Reads => Next.Reads, First_Index => Next.First_Index, Last_Index => Next.Last_Index)
              else Tail = Expression_Tail
                (Text, Names, Next, Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating,
                 Context_First, Facts, Declaration_Count, Exec_Context, Catalog, Policy)));
            State := Expression_Step (Text, Names, State, Scalar_Names, Integer_Hidden,
              Arrays, Initials, Elaborating, Context_First, Facts, Declaration_Count,
              Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy);
         end;
      end loop;
      if State.Position = 0 then return Invalid_Expression; end if;
      return (After => State.Position, Minimum_Length => State.Minimum_Length, Static_Length => State.Static_Length,
              Dynamic_Count => State.Dynamic_Count, Named_Seen => State.Named_Seen, Empty_Value => State.Empty_Value,
         Reads => State.Reads,
         First_Index => State.First_Index, Last_Index => State.Last_Index);
   end Expression_At;

   function Fits (Value : Expression_Result; Capacity : Capacity_Value) return Boolean
     with Global => null;
   function Fits (Value : Expression_Result; Capacity : Capacity_Value) return Boolean is
     (Value.After /= 0
      and then (Value.Empty_Value
        or else Value.Static_Length + Value.Dynamic_Count * Capacity <= Max_Source_Length));

   function New_Name_Allowed
     (Text : String; State : Parser_State; First, After : Literal_Position;
      Arguments : Boolean) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State)
         and then First <= Text'Last + 1 and then After <= Text'Last + 1;
   function New_Name_Allowed
     (Text : String; State : Parser_State; First, After : Literal_Position;
      Arguments : Boolean) return Boolean is
     (First /= 0 and then After > First
      and then not Forbidden_Name (Text, First, After)
      and then (State.Package_First = 0 or else not Equal_Name
        (Text, State.Package_First, State.Package_After, First, After))
      and then (not Arguments or else not Forbidden_Argument_Name (Text, First, After))
      and then Lookup_Name (Text, State.Names, First, After) = 0
      and then Scalar_Expressions.Lookup (Text, State.Scalar_Names, First, After) = 0
      and then Array_Bindings.Lookup (Text, State.Array_Names.Names, First, After) = 0
      and then Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, First, After) = 0
      and then Lookup_Boolean (Text, State.Boolean_Names, First, After) = 0
      and then Lookup_Subtype (Text, State.Subtype_Names, First, After) = 0
      and then not Formal_Hides (Text, State, First, After)
      and then (State.Pure or else
        (Functions.Lookup (Text, State.Functions, First, After) = 0
         and then Procedures.Lookup (Text, State.Procedures, First, After) = 0)));

   function Add_Binding
     (State : Parser_State; First, After : Literal_Position;
      Value : Value_Result; Mutable : Boolean; Following : Literal_Position;
      Character_Object : Boolean := False)
      return Parser_State
     with Global => null,
       Pre => State.Names.Count < Max_Bindings
         and then Fixed_Bounds_Valid
           (Value.Static_Length, Value.Dynamic_Seen, Character_Object,
            Value.First_Index.Lower, Value.Last_Index.Lower, State.Names.Count + 1);
   function Add_Binding
     (State : Parser_State; First, After : Literal_Position;
      Value : Value_Result; Mutable : Boolean; Following : Literal_Position;
      Character_Object : Boolean := False)
      return Parser_State is
     (State with delta Position => Following,
        Direct_Uses => Names.With_Validity_Query (State.Direct_Uses, Value.Reads.Queries_Validity),
        Direct_Callees => Packages.Union_Callees (State.Direct_Callees, Value.Reads.Direct_Callees),
        Names => (Count => State.Names.Count + 1,
          Items => (State.Names.Items with delta State.Names.Count + 1 =>
            (First => First, After => After, Value_First => Value.Value_First,
             Static_Length => Value.Static_Length, Dynamic => Value.Dynamic_Seen,
             Mutable => Mutable, Is_Character => Character_Object,
             First_Index => Value.First_Index.Lower, Last_Index => Value.Last_Index.Lower))));

   type Scalar_Constraint_Result is record
      After : Literal_Position;
      Bounds : Scalars.Interval;
   end record;
   function Scalar_Constraint_At
     (Text : String; Position : Literal_Position;
      Scalar_Names : Scalar_Expressions.Environment;
      Base_Bounds : Scalars.Interval := Scalars.Full;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata) return Scalar_Constraint_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1
         and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names)
         and then Array_Bindings.Valid_Metadata (Text, Arrays),
       Post => Scalar_Constraint_At'Result.After = 0
         or else Scalar_Constraint_At'Result.After in Position .. Text'Last + 1;
   function Scalar_Constraint_At
     (Text : String; Position : Literal_Position;
      Scalar_Names : Scalar_Expressions.Environment;
      Base_Bounds : Scalars.Interval := Scalars.Full;
      Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata) return Scalar_Constraint_Result is
     (declare Range_After : constant Literal_Position := Take_Token (Text, Position, Range_Keyword);
      Low : constant Scalar_Expressions.Expression_Result :=
        Read_Integer_Expression (Text, Range_After, Scalar_Names, Arrays => Arrays);
      Delimiter_After : constant Literal_Position :=
        Take_Token (Text, Low.After, Range_Delimiter);
      High : constant Scalar_Expressions.Expression_Result :=
        Read_Integer_Expression
          (Text, Delimiter_After, Scalar_Names, Arrays => Arrays);
      begin
        (if Range_After = 0 then (Position, Base_Bounds)
         elsif Low.After = 0 or else Delimiter_After = 0 or else High.After = 0
           or else not Low.Static or else not High.Static
           or else Scalars.Is_Empty (Low.Bounds) or else Scalars.Is_Empty (High.Bounds)
           or else Low.Bounds.Lower /= Low.Bounds.Upper
           or else High.Bounds.Lower /= High.Bounds.Upper
           or else High.Bounds.Lower < Low.Bounds.Lower
           or else Low.Bounds.Lower < Base_Bounds.Lower
           or else High.Bounds.Lower > Base_Bounds.Upper
         then (0, Scalars.Empty)
         else (High.After, (Low.Bounds.Lower, High.Bounds.Lower))));

   function Scalar_Type_At
     (Text : String; State : Parser_State; Position : Literal_Position)
      return Scalar_Constraint_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State) and then Position <= Text'Last + 1,
       Post => (Runtime => Scalar_Type_At'Result.After = 0
         or else (Scalar_Type_At'Result.After in Position + 1 .. Text'Last + 1
           and then not Scalars.Is_Empty (Scalar_Type_At'Result.Bounds)),
         Static => (if Scalar_Type_At'Result.After /= 0 then Position > 0
           and then Skip_At (Text, Position) < Scalar_Type_At'Result.After));
   function Scalar_Type_At
     (Text : String; State : Parser_State; Position : Literal_Position)
      return Scalar_Constraint_Result is
     (declare Reference : constant Scalar_Expressions.Name_Reference :=
                Scalar_Expressions.Read_Reference (Text, Position);
              First : constant Literal_Position := Reference.First;
              After : constant Literal_Position := Reference.After;
              Target : constant Subtype_Count :=
                Lookup_Subtype (Text, State.Subtype_Names, First, After,
                  Reference.Qualifier_First, Reference.Qualifier_After);
      begin
        (if First = 0 or else After <= First then (0, Scalars.Empty)
         elsif Reference.Qualifier_First /= 0 then
           (if Target /= 0 then (After, State.Subtype_Names.Items (Target).Bounds)
            else (0, Scalars.Empty))
         elsif Lookup_Name (Text, State.Names, First, After) /= 0
           or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, First, After) /= 0
           or else Array_Bindings.Lookup (Text, State.Array_Names.Names, First, After) /= 0
           or else Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, First, After) /= 0
           or else Lookup_Boolean (Text, State.Boolean_Names, First, After) /= 0
           or else Functions.Lookup (Text, State.Functions, First, After) /= 0
           or else Procedures.Lookup (Text, State.Procedures, First, After) /= 0
           or else Formal_Hides (Text, State, First, After)
           or else (State.Hiding.Integer_Hidden and then Name_Is (Text, First, After, "integer"))
         then (0, Scalars.Empty)
         elsif Name_Is (Text, First, After, "integer") then (After, Scalars.Full)
         elsif Target /= 0 then (After, State.Subtype_Names.Items (Target).Bounds)
         else (0, Scalars.Empty)));

   function Array_Type_At
     (Text : String; State : Parser_State; Position : Literal_Position)
      return Array_Bindings.Type_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State) and then Position <= Text'Last + 1,
       Post => (Runtime => Array_Type_At'Result <= State.Array_Names.Names.Types.Count,
         Static => (if Array_Type_At'Result /= 0 then Position > 0));
   function Array_Type_At
     (Text : String; State : Parser_State; Position : Literal_Position)
      return Array_Bindings.Type_Count is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
       After : constant Literal_Position := Name_After (Text, First);
      begin (if First = 0 or else After <= First
        or else Lookup_Name (Text, State.Names, First, After) /= 0
        or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, First, After) /= 0
        or else Array_Bindings.Lookup (Text, State.Array_Names.Names, First, After) /= 0
        or else Lookup_Boolean (Text, State.Boolean_Names, First, After) /= 0
        or else Functions.Lookup (Text, State.Functions, First, After) /= 0
        or else Procedures.Lookup (Text, State.Procedures, First, After) /= 0
        or else Formal_Hides (Text, State, First, After)
       then 0 else Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, First, After)));

   function Array_Type_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Array_Type_Declaration_At'Result)
         and then (Array_Type_Declaration_At'Result.Position = 0
           or else Array_Type_Declaration_At'Result.Position > State.Position);
   function Array_Type_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State is
      First : constant Literal_Position := Skip_At
        (Text, Take_Token (Text, State.Position, Type_Keyword));
      After : constant Literal_Position := Name_After (Text, First);
      Start : constant Literal_Position := Take_Token (Text,
        Take_Token (Text, Take_Token (Text, After, Is_Keyword), Array_Keyword), Left_Parenthesis);
      Low : constant Scalar_Expressions.Expression_Result := Read_Integer_Expression
        (Text, Start, State.Scalar_Names, Arrays => State.Array_Names.Names);
      High : constant Scalar_Expressions.Expression_Result := Read_Integer_Expression
        (Text, Take_Token (Text, Low.After, Range_Delimiter), State.Scalar_Names,
         Arrays => State.Array_Names.Names);
      Component : constant Scalar_Constraint_Result := Scalar_Type_At (Text, State,
        Take_Token (Text, Take_Token (Text, High.After, Right_Parenthesis), Of_Keyword));
      Following : constant Literal_Position := Take_Token (Text, Component.After, Semicolon);
   begin
      if Start = 0 or else Following <= State.Position or else State.Pure
        or else not New_Name_Allowed (Text, State, First, After, Arguments)
        or else Name_Is (Text, First, After, "integer")
        or else State.Array_Names.Names.Types.Count = Array_Bindings.Max_Types
        or else Low.After = 0 or else High.After = 0 or else Component.After = 0
        or else not Low.Static or else not High.Static
        or else Scalars.Is_Empty (Low.Bounds) or else Scalars.Is_Empty (High.Bounds)
        or else Low.Bounds.Lower /= Low.Bounds.Upper or else High.Bounds.Lower /= High.Bounds.Upper
        or else Low.Bounds.Lower > High.Bounds.Lower
        or else Scalars.Wide (High.Bounds.Lower) - Scalars.Wide (Low.Bounds.Lower)
          >= Scalars.Wide (Array_Bindings.Max_Elements)
      then return Invalid_State; end if;
      return (State with delta Position => Following,
        Array_Names => (State.Array_Names with delta Names =>
          (State.Array_Names.Names with delta Types =>
            (Count => State.Array_Names.Names.Types.Count + 1,
             Items => (State.Array_Names.Names.Types.Items with delta
               State.Array_Names.Names.Types.Count + 1 =>
                 (First, After, (Low.Bounds.Lower, High.Bounds.Lower), Component.Bounds))))),
        Subtype_Names => (State.Subtype_Names with delta
          True_Hidden => State.Subtype_Names.True_Hidden or else Name_Is (Text, First, After, "true"),
          False_Hidden => State.Subtype_Names.False_Hidden or else Name_Is (Text, First, After, "false"),
          Hidden_Calls => (for Operation in Names.Operation_Kind =>
            State.Subtype_Names.Hidden_Calls (Operation) or else Name_Is (Text, First, After,
              (case Operation is
                when Names.Output_Call => "put_line",
                when Names.Partial_Output_Call => "put",
                when Names.Argument_Call => "first_or_default",
                when Names.Validity_Call => "input_is_valid",
                when Names.Reject_Call => "reject")))));
   end Array_Type_Declaration_At;

   function Subtype_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Subtype_Declaration_At'Result)
         and then (Subtype_Declaration_At'Result.Position = 0
           or else Subtype_Declaration_At'Result.Position > State.Position);
   function Subtype_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State is
     (declare First : constant Literal_Position :=
                Skip_At (Text, Take_Token (Text, State.Position, Subtype_Keyword));
              After : constant Literal_Position := Name_After (Text, First);
              Type_First : constant Literal_Position :=
                Skip_At (Text, Take_Token (Text, After, Is_Keyword));
              Type_After : constant Literal_Position := Take_Token (Text, Type_First, Integer_Name);
              Constraint : constant Scalar_Constraint_Result :=
                Scalar_Constraint_At (Text, Type_After, State.Scalar_Names, Arrays => State.Array_Names.Names);
              Following : constant Literal_Position := Take_Token (Text, Constraint.After, Semicolon);
      begin
        (if not New_Name_Allowed (Text, State, First, After, Arguments)
           or else Name_Is (Text, First, After, "integer")
           or else State.Subtype_Names.Count = Max_Subtype_Bindings
           or else Type_After = 0 or else Take_Token (Text, Type_After, Range_Keyword) = 0
           or else Constraint.After = 0 or else Following <= State.Position
           or else Scalars.Is_Empty (Constraint.Bounds)
           or else Lookup_Name (Text, State.Names, Type_First, Type_After) /= 0
           or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, Type_First, Type_After) /= 0
           or else Array_Bindings.Lookup (Text, State.Array_Names.Names, Type_First, Type_After) /= 0
           or else Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, Type_First, Type_After) /= 0
           or else Lookup_Boolean (Text, State.Boolean_Names, Type_First, Type_After) /= 0
           or else Functions.Lookup (Text, State.Functions, Type_First, Type_After) /= 0
           or else Procedures.Lookup (Text, State.Procedures, Type_First, Type_After) /= 0
           or else Formal_Hides (Text, State, Type_First, Type_After)
           or else (State.Hiding.Integer_Hidden and then Name_Is (Text, Type_First, Type_After, "integer"))
           or else (State.Hiding.Boolean_Hidden and then Name_Is (Text, Type_First, Type_After, "boolean"))
           or else (State.Hiding.Character_Hidden and then Name_Is (Text, Type_First, Type_After, "character"))
         then Invalid_State
         else (State with delta Position => Following,
           Hiding => (State.Hiding with delta
             IO_Hidden => State.Hiding.IO_Hidden or Name_Is (Text, First, After, "silver_io"),
             Arguments_Hidden => State.Hiding.Arguments_Hidden or Name_Is (Text, First, After, "silver_arguments")),
           Subtype_Names =>
             (Count => State.Subtype_Names.Count + 1,
              Items => (State.Subtype_Names.Items with delta State.Subtype_Names.Count + 1 =>
                (First, After, Constraint.Bounds, 0, 0)),
              True_Hidden => State.Subtype_Names.True_Hidden or else Name_Is (Text, First, After, "true"),
              False_Hidden => State.Subtype_Names.False_Hidden or else Name_Is (Text, First, After, "false"),
              Hidden_Calls =>
                (for Operation in Names.Operation_Kind =>
                  State.Subtype_Names.Hidden_Calls (Operation) or else
                    Name_Is (Text, First, After,
                      (case Operation is
                        when Names.Output_Call => "put_line",
                        when Names.Partial_Output_Call => "put",
                        when Names.Argument_Call => "first_or_default",
                        when Names.Validity_Call => "input_is_valid",
                        when Names.Reject_Call => "reject")))))));

   function Integer_Initializer
     (Text : String; State : Parser_State; Position, First, After : Literal_Position;
      Catalog : Function_Catalog) return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then After <= Text'Last + 1
         and then Valid_State (Text, State) and then Valid_Function_Catalog (Text, Catalog),
       Post => (Runtime => (if Integer_Initializer'Result.After /= 0 then
           Integer_Initializer'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, No_Watched_Object,
           Integer_Initializer'Result.After, Integer_Initializer'Result.Reads));
   function Integer_Initializer
     (Text : String; State : Parser_State; Position, First, After : Literal_Position;
      Catalog : Function_Catalog) return Scalar_Expressions.Expression_Result is
     (declare
        Context : constant Body_Context := Initialization_Context (State, First, After);
      begin Read_Integer_Expression (Text, Position, Context.Scalar_Names, Context.Mask_First, Context.Mask_After,
        Arrays => Context.Array_Names, Initials => State.Array_Names.Values, Elaborating => True,
        Facts => Initial_Flow (Context), Declaration_Count => Context.Declaration_Count,
        Exec_Context => Context, Catalog => Catalog));

   function Scalar_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Scalar_Declaration_At'Result)
         and then (Scalar_Declaration_At'Result.Position = 0
           or else (Scalar_Declaration_At'Result.Position > State.Position
             and then Scalar_Declaration_At'Result.Functions = State.Functions
             and then Scalar_Declaration_At'Result.Procedures = State.Procedures
             and then Scalar_Declaration_At'Result.First_Procedure_Parameter = State.First_Procedure_Parameter
             and then Scalar_Declaration_At'Result.First_Parameter = State.First_Parameter
             and then Scalar_Declaration_At'Result.Pure = State.Pure));
   function Scalar_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State is
     (declare First : constant Literal_Position := Skip_At (Text, State.Position);
      After : constant Literal_Position := Name_After (Text, First);
      Colon_After : constant Literal_Position := Take_Token (Text, After, Colon);
      Constant_After : constant Literal_Position := Take_Token (Text, Colon_After, Constant_Keyword);
      Type_First : constant Literal_Position := Skip_At (Text,
        (if Constant_After /= 0 then Constant_After else Colon_After));
      Type_Mark : constant Scalar_Constraint_Result := Scalar_Type_At (Text, State, Type_First);
      Type_After : constant Literal_Position := Type_Mark.After;
      Constraint : constant Scalar_Constraint_Result :=
        Scalar_Constraint_At (Text, Type_After, State.Scalar_Names, Type_Mark.Bounds, State.Array_Names.Names);
      Value : constant Scalar_Expressions.Expression_Result :=
        Integer_Initializer
          (Text, State, Take_Token (Text, Constraint.After, Assignment), First, After, Catalog);
      Following : constant Literal_Position := Take_Token (Text, Value.After, Semicolon);
      begin
        (if not New_Name_Allowed (Text, State, First, After, Arguments)
        or else Type_After = 0 or else Constraint.After = 0 or else Following <= State.Position
        or else State.Scalar_Names.Count = Scalar_Expressions.Max_Bindings
        or else Scalars.Is_Empty (Value.Bounds)
        or else Value.Bounds.Lower < Constraint.Bounds.Lower
        or else Constraint.Bounds.Upper < Value.Bounds.Upper
        or else Name_Is (Text, First, After, "integer")
        or else Lookup_Name (Text, State.Names, Type_First, Type_After) /= 0
        or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, Type_First, Type_After) /= 0
        or else Array_Bindings.Lookup (Text, State.Array_Names.Names, Type_First, Type_After) /= 0
           or else Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, Type_First, Type_After) /= 0
         then Invalid_State
         else (State with delta Position => Following,
        Direct_Uses => Names.With_Validity_Query (State.Direct_Uses, Value.Reads.Queries_Validity),
        Direct_Callees => Packages.Union_Callees (State.Direct_Callees, Value.Reads.Direct_Callees),
        Scalar_Names => Scalar_Expressions.Append
          (State.Scalar_Names,
           (First, After, Value.Bounds, Constant_After /= 0 and then Value.Static,
            Constraint.Bounds, Constant_After = 0, 0, 0)))));

   function Character_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Character_Declaration_At'Result)
         and then (Character_Declaration_At'Result.Position = 0
           or else Character_Declaration_At'Result.Position > State.Position);
   function Character_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
   is
      First : constant Literal_Position := Skip_At (Text, State.Position);
      After : constant Literal_Position := Name_After (Text, First);
      Colon_After : constant Literal_Position := Take_Token (Text, After, Colon);
      Constant_After : constant Literal_Position := Take_Token (Text, Colon_After, Constant_Keyword);
      Type_First : constant Literal_Position := Skip_At
        (Text, (if Constant_After /= 0 then Constant_After else Colon_After));
      Type_After : constant Literal_Position := Take_Token (Text, Type_First, Character_Name);
      Context : constant Body_Context := Initialization_Context (State, First, After);
      Value : constant Value_Result := Character_At
        (Text, Take_Token (Text, Type_After, Assignment), State.Names, State.Scalar_Names,
         State.Array_Names.Names, State.Array_Names.Values, True,
         Facts => Initial_Flow (Context), Declaration_Count => Context.Declaration_Count,
         Exec_Context => Context, Catalog => Catalog);
      Following : constant Literal_Position := Take_Token (Text, Value.After, Semicolon);
   begin
      if not New_Name_Allowed (Text, State, First, After, Arguments)
        or else Type_After = 0 or else Following <= State.Position or else State.Names.Count = Max_Bindings
        or else Name_Is (Text, First, After, "character")
        or else Lookup_Name (Text, State.Names, Type_First, Type_After) /= 0
        or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, Type_First, Type_After) /= 0
        or else Array_Bindings.Lookup (Text, State.Array_Names.Names, Type_First, Type_After) /= 0
           or else Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, Type_First, Type_After) /= 0
        or else Lookup_Subtype (Text, State.Subtype_Names, Type_First, Type_After) /= 0
        or else Lookup_Boolean (Text, State.Boolean_Names, Type_First, Type_After) /= 0
           or else Functions.Lookup (Text, State.Functions, Type_First, Type_After) /= 0
           or else Procedures.Lookup (Text, State.Procedures, Type_First, Type_After) /= 0
           or else Formal_Hides (Text, State, Type_First, Type_After)
           or else (State.Hiding.Integer_Hidden and then Name_Is (Text, Type_First, Type_After, "integer"))
           or else (State.Hiding.Boolean_Hidden and then Name_Is (Text, Type_First, Type_After, "boolean"))
           or else (State.Hiding.Character_Hidden and then Name_Is (Text, Type_First, Type_After, "character"))
      then return Invalid_State; end if;
      return Add_Binding (State, First, After, Value, Constant_After = 0,
        Following, Character_Object => True);
   end Character_Declaration_At;

   function String_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State),
       Post => Valid_State (Text, String_Declaration_At'Result)
         and then (String_Declaration_At'Result.Position = 0
           or else String_Declaration_At'Result.Position > State.Position);
   function String_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State is
     (declare First : constant Literal_Position := Skip_At (Text, State.Position);
              After : constant Literal_Position := Name_After (Text, First);
              Colon_After : constant Literal_Position := Take_Token (Text, After, Colon);
              Constant_After : constant Literal_Position := Take_Token (Text, Colon_After, Constant_Keyword);
              Type_After : constant Literal_Position := Take_Token (Text,
                (if Constant_After /= 0 then Constant_After else Colon_After), String_Name);
              Context : constant Body_Context := Initialization_Context (State, First, After);
              Value : constant Expression_Result := Expression_At
                (Text, Take_Token (Text, Type_After, Assignment), State.Names, State.Scalar_Names,
                 (First /= 0 and then After > First
                   and then Take_Token (Text, First, Integer_Name) = After)
                   or else Boolean_Hides_Integer (Text, State.Boolean_Names)
                   or else State.Hiding.Integer_Hidden,
                 State.Array_Names.Names, State.Array_Names.Values, True, State.Context_First,
                 Facts => Initial_Flow (Context), Declaration_Count => Context.Declaration_Count,
                 Exec_Context => Context, Catalog => Catalog);
              Following : constant Literal_Position := Take_Token (Text, Value.After, Semicolon);
      begin
        (if not New_Name_Allowed (Text, State, First, After, Arguments)
           or else Following = 0 or else State.Names.Count = Max_Bindings
           or else Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types,
             Skip_At (Text, (if Constant_After /= 0 then Constant_After else Colon_After)), Type_After) /= 0
           or else not Fits (Value, Max_Source_Length)
           or else Value.Empty_Value or else Value.Minimum_Length /= Value.Static_Length
           or else (Value.Dynamic_Count = 0 and then
             (Scalars.Is_Empty (Value.First_Index) or else Scalars.Is_Empty (Value.Last_Index)
              or else Value.First_Index.Lower /= Value.First_Index.Upper
              or else Value.Last_Index.Lower /= Value.Last_Index.Upper))
           or else not Fixed_Bounds_Valid
             (Value.Static_Length, Value.Dynamic_Count = 1, False,
              Value.First_Index.Lower, Value.Last_Index.Lower, State.Names.Count + 1)
         then Invalid_State
         else Add_Binding (State, First, After,
           (After => Value.After, Value_First => 0, Minimum_Length => Value.Minimum_Length,
            Static_Length => Value.Static_Length, Dynamic_Seen => Value.Dynamic_Count = 1,
            Nonliteral_Seen => Value.Named_Seen, Empty_Value => Value.Empty_Value, Reference => 0,
            Operands => 1, First_Index => Value.First_Index, Last_Index => Value.Last_Index, Reads => Value.Reads),
           Constant_After = 0, Following)));

   --  Share this exact successor in the model and executable loop.  Distinct
   --  array delta aggregates supply only pointwise equality to the prover.
   function Put_Array_Value
     (State : Parser_State; Value : Scalars.Interval; Reads : Scalar_Expressions.Read_Effect) return Parser_State is
     (State with delta Direct_Uses => Names.With_Validity_Query (State.Direct_Uses, Reads.Queries_Validity),
       Direct_Callees => Packages.Union_Callees (State.Direct_Callees, Reads.Direct_Callees),
       Array_Names => (State.Array_Names with delta
       Used => State.Array_Names.Used + 1,
       Values => (State.Array_Names.Values with delta State.Array_Names.Used + 1 => Value)))
     with Global => null, Pre => State.Array_Names.Used < Array_Bindings.Max_Elements;

   function Add_Array_Binding
     (Text : String; State : Parser_State; First, After : Literal_Position;
      Bounds : Scalars.Interval; Offset, Length : Array_Bindings.Element_Count;
      Mutable : Boolean; Following : Literal_Position;
      Component_Bounds : Scalars.Interval; Boolean_Elements : Boolean := False;
      Type_Id : Array_Bindings.Type_Count := 0) return Parser_State is
     (State with delta Position => Following,
       Array_Names => (State.Array_Names with delta Names =>
         (State.Array_Names.Names with delta Count => State.Array_Names.Names.Count + 1,
          Items => (State.Array_Names.Names.Items with delta State.Array_Names.Names.Count + 1 =>
            (First, After, Bounds, Offset, Length, Mutable, Component_Bounds, Boolean_Elements, Type_Id, 0)))))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State)
         and then State.Array_Names.Names.Count < Array_Bindings.Max_Bindings
         and then First > 0 and then Valid_Name_State (Text, First, After)
         and then Array_Bindings.Valid_Binding ((First, After, Bounds, Offset, Length, Mutable, Component_Bounds, Boolean_Elements, Type_Id, 0))
         and then Type_Id <= State.Array_Names.Names.Types.Count
         and then (if Type_Id /= 0 then
           Bounds = State.Array_Names.Names.Types.Items (Type_Id).Bounds
           and then Component_Bounds = State.Array_Names.Names.Types.Items (Type_Id).Component_Bounds)
         and then Offset + Length <= State.Array_Names.Used
         and then (if State.Array_Names.Names.Count > 0 then
           State.Array_Names.Names.Items (State.Array_Names.Names.Count).View_Slot = 0 and then Offset >=
           State.Array_Names.Names.Items (State.Array_Names.Names.Count).Offset
             + State.Array_Names.Names.Items (State.Array_Names.Names.Count).Length)
         and then Following <= Text'Last + 1,
       Post => Valid_State (Text, Add_Array_Binding'Result)
         and then Add_Array_Binding'Result.Position = Following;

   --  Keep the fixed-array extensionality checks separate from the
   --  enclosing parser record's logical equality check.
   function Same_Parser_String_Items (Left, Right : Binding_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Binding_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Scalar_Items
     (Left, Right : Scalar_Expressions.Binding_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Scalar_Expressions.Binding_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Array_Types
     (Left, Right : Array_Bindings.Type_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Array_Bindings.Type_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);

   function Same_Parser_Array_Items
     (Left, Right : Array_Bindings.Binding_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Array_Bindings.Binding_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Elements
     (Left, Right : Array_Bindings.Element_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Array_Bindings.Element_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Subtype_Items
     (Left, Right : Subtype_Binding_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Subtype_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Subtype_Visibility
     (Left, Right : Subtype_Visibility) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Operation in Names.Operation_Kind =>
        Left (Operation) = Right (Operation)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Boolean_Items
     (Left, Right : Boolean_Binding_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Boolean_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Function_Items
     (Left, Right : Functions.Signature_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Functions.Function_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Formal_Items
     (Left, Right : Functions.Formal_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Functions.Formal_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Procedure_Items
     (Left, Right : Procedures.Signature_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Procedures.Procedure_Index =>
        Left (Index) = Right (Index)
        and then Same_Parser_Subtype_Visibility
          (Left (Index).Effects.Direct_Uses, Right (Index).Effects.Direct_Uses)
        and then Same_Parser_Subtype_Visibility
          (Left (Index).Effects.Transitive_Uses, Right (Index).Effects.Transitive_Uses)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_Procedure_Formals
     (Left, Right : Procedures.Formal_Array) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Procedures.Formal_Index => Left (Index) = Right (Index)))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Parser_State (Left, Right : Parser_State) return Boolean is
     (Left.Position = Right.Position
      and then Left.Context_First = Right.Context_First
      and then Left.Package_First = Right.Package_First
      and then Left.Package_After = Right.Package_After
      and then Left.Functions.Count = Right.Functions.Count
      and then Same_Parser_Function_Items (Left.Functions.Items, Right.Functions.Items)
      and then Left.Functions.Parameter_Count = Right.Functions.Parameter_Count
      and then Same_Parser_Formal_Items (Left.Functions.Parameters, Right.Functions.Parameters)
      and then Left.Procedures.Count = Right.Procedures.Count
      and then Same_Parser_Procedure_Items (Left.Procedures.Items, Right.Procedures.Items)
      and then Left.Procedures.Parameter_Count = Right.Procedures.Parameter_Count
      and then Same_Parser_Procedure_Formals (Left.Procedures.Parameters, Right.Procedures.Parameters)
      and then Left.First_Procedure_Parameter = Right.First_Procedure_Parameter
      and then Left.Pure = Right.Pure
      and then Left.Assigned_In_Functions = Right.Assigned_In_Functions
      and then Left.Direct_Uses = Right.Direct_Uses
      and then (for all I in Packages.Routine_Index => Left.Direct_Callees (I) = Right.Direct_Callees (I))
      and then Left.Hiding = Right.Hiding
      and then Left.First_Parameter = Right.First_Parameter
      and then Left.Names.Count = Right.Names.Count
      and then Same_Parser_String_Items (Left.Names.Items, Right.Names.Items)
      and then Left.Scalar_Names.Count = Right.Scalar_Names.Count
      and then Same_Parser_Scalar_Items (Left.Scalar_Names.Items, Right.Scalar_Names.Items)
      and then Left.Array_Names.Names.Types.Count = Right.Array_Names.Names.Types.Count
      and then Same_Parser_Array_Types (Left.Array_Names.Names.Types.Items, Right.Array_Names.Names.Types.Items)
      and then Left.Array_Names.Names.Count = Right.Array_Names.Names.Count
      and then Same_Parser_Array_Items (Left.Array_Names.Names.Items, Right.Array_Names.Names.Items)
      and then Left.Array_Names.Used = Right.Array_Names.Used
      and then Same_Parser_Elements (Left.Array_Names.Values, Right.Array_Names.Values)
      and then Left.Subtype_Names.Count = Right.Subtype_Names.Count
      and then Same_Parser_Subtype_Items (Left.Subtype_Names.Items, Right.Subtype_Names.Items)
      and then Same_Parser_Subtype_Visibility
        (Left.Subtype_Names.Hidden_Calls, Right.Subtype_Names.Hidden_Calls)
      and then Left.Subtype_Names.True_Hidden = Right.Subtype_Names.True_Hidden
      and then Left.Subtype_Names.False_Hidden = Right.Subtype_Names.False_Hidden
      and then Left.Boolean_Names.Count = Right.Boolean_Names.Count
      and then Same_Parser_Boolean_Items (Left.Boolean_Names.Items, Right.Boolean_Names.Items)
      and then Left.Dynamic_First = Right.Dynamic_First and then Left.Dynamic_After = Right.Dynamic_After
      and then Left.Target = Right.Target and then Left.Capacity = Right.Capacity)
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);

   procedure Lemma_Parser_State_Equality (Left, Right : Parser_State)
     with Ghost => Static, Global => null,
       Pre => Same_Parser_State (Left, Right),
       Post => Left = Right and then Same_Parser_State (Left, Right)
   is
   begin
      --  Isolate Ada record equality from the declaration's branch context.
      --  The checked Logical_Equal premise supplies logical state identity.
      null;
   end Lemma_Parser_State_Equality;

   procedure Lemma_Parser_State_Same (Left, Right : Parser_State)
     with Ghost => Static, Global => null,
       Pre => Left = Right,
       Post => Same_Parser_State (Left, Right)
   is
   begin
      --  All component arrays have fixed bounds. Equal records therefore
      --  have equal same-index cells, including inactive storage and types.
      pragma Assert (Static => Left.Functions.Items = Right.Functions.Items);
      pragma Assert (Static =>
        (for all Index in Functions.Function_Index =>
          Left.Functions.Items (Index) = Right.Functions.Items (Index)));
      pragma Assert (Static => Same_Parser_Function_Items
        (Left.Functions.Items, Right.Functions.Items));
      pragma Assert (Static => Left.Functions.Parameters = Right.Functions.Parameters);
      pragma Assert (Static =>
        (for all Index in Functions.Formal_Index =>
          Left.Functions.Parameters (Index) = Right.Functions.Parameters (Index)));
      pragma Assert (Static => Same_Parser_Formal_Items
        (Left.Functions.Parameters, Right.Functions.Parameters));
      pragma Assert (Static => Left.Procedures.Items = Right.Procedures.Items);
      pragma Assert (Static =>
        (for all Index in Procedures.Procedure_Index =>
          Left.Procedures.Items (Index) = Right.Procedures.Items (Index)));
      pragma Assert (Static =>
        (for all Index in Procedures.Procedure_Index =>
          (for all Operation in Names.Operation_Kind =>
            Left.Procedures.Items (Index).Effects.Direct_Uses (Operation) =
              Right.Procedures.Items (Index).Effects.Direct_Uses (Operation)
            and then Left.Procedures.Items (Index).Effects.Transitive_Uses (Operation) =
              Right.Procedures.Items (Index).Effects.Transitive_Uses (Operation))));
      pragma Assert (Static =>
        (for all Index in Procedures.Procedure_Index =>
          Same_Parser_Subtype_Visibility
            (Left.Procedures.Items (Index).Effects.Direct_Uses,
             Right.Procedures.Items (Index).Effects.Direct_Uses)
          and then Same_Parser_Subtype_Visibility
            (Left.Procedures.Items (Index).Effects.Transitive_Uses,
             Right.Procedures.Items (Index).Effects.Transitive_Uses)));
      pragma Assert (Static => Same_Parser_Procedure_Items
        (Left.Procedures.Items, Right.Procedures.Items));
      pragma Assert (Static => Left.Procedures.Parameters = Right.Procedures.Parameters);
      pragma Assert (Static =>
        (for all Index in Procedures.Formal_Index =>
          Left.Procedures.Parameters (Index) = Right.Procedures.Parameters (Index)));
      pragma Assert (Static => Same_Parser_Procedure_Formals
        (Left.Procedures.Parameters, Right.Procedures.Parameters));
      pragma Assert (Static => Left.Names.Items = Right.Names.Items);
      pragma Assert (Static =>
        (for all Index in Binding_Index =>
          Left.Names.Items (Index) = Right.Names.Items (Index)));
      pragma Assert (Static => Same_Parser_String_Items
        (Left.Names.Items, Right.Names.Items));
      pragma Assert (Static => Left.Scalar_Names.Items = Right.Scalar_Names.Items);
      pragma Assert (Static =>
        (for all Index in Scalar_Expressions.Binding_Index =>
          Left.Scalar_Names.Items (Index) = Right.Scalar_Names.Items (Index)));
      pragma Assert (Static => Same_Parser_Scalar_Items
        (Left.Scalar_Names.Items, Right.Scalar_Names.Items));
      pragma Assert (Static => Left.Array_Names.Names.Types.Items = Right.Array_Names.Names.Types.Items);
      pragma Assert (Static =>
        (for all Index in Array_Bindings.Type_Index =>
          Left.Array_Names.Names.Types.Items (Index) = Right.Array_Names.Names.Types.Items (Index)));
      pragma Assert (Static => Same_Parser_Array_Types
        (Left.Array_Names.Names.Types.Items, Right.Array_Names.Names.Types.Items));
      pragma Assert (Static => Left.Array_Names.Names.Items = Right.Array_Names.Names.Items);
      pragma Assert (Static =>
        (for all Index in Array_Bindings.Binding_Index =>
          Left.Array_Names.Names.Items (Index) = Right.Array_Names.Names.Items (Index)));
      pragma Assert (Static => Same_Parser_Array_Items
        (Left.Array_Names.Names.Items, Right.Array_Names.Names.Items));
      pragma Assert (Static => Left.Array_Names.Values = Right.Array_Names.Values);
      pragma Assert (Static =>
        (for all Index in Array_Bindings.Element_Index =>
          Left.Array_Names.Values (Index) = Right.Array_Names.Values (Index)));
      pragma Assert (Static => Same_Parser_Elements
        (Left.Array_Names.Values, Right.Array_Names.Values));
      pragma Assert (Static => Left.Subtype_Names.Items = Right.Subtype_Names.Items);
      pragma Assert (Static =>
        (for all Index in Subtype_Index =>
          Left.Subtype_Names.Items (Index) = Right.Subtype_Names.Items (Index)));
      pragma Assert (Static => Same_Parser_Subtype_Items
        (Left.Subtype_Names.Items, Right.Subtype_Names.Items));
      pragma Assert (Static => Left.Subtype_Names.Hidden_Calls = Right.Subtype_Names.Hidden_Calls);
      pragma Assert (Static =>
        (for all Index in Names.Operation_Kind =>
          Left.Subtype_Names.Hidden_Calls (Index) = Right.Subtype_Names.Hidden_Calls (Index)));
      pragma Assert (Static => Same_Parser_Subtype_Visibility
        (Left.Subtype_Names.Hidden_Calls, Right.Subtype_Names.Hidden_Calls));
      pragma Assert (Static => Left.Boolean_Names.Items = Right.Boolean_Names.Items);
      pragma Assert (Static =>
        (for all Index in Boolean_Index =>
          Left.Boolean_Names.Items (Index) = Right.Boolean_Names.Items (Index)));
      pragma Assert (Static => Same_Parser_Boolean_Items
        (Left.Boolean_Names.Items, Right.Boolean_Names.Items));
   end Lemma_Parser_State_Same;

   --  A Boolean initializer is checked in the declaration's incoming state.
   --  Aggregate elements retain the cursor and reads without storing truth or path refinements.
   function Boolean_Initializer_Model
     (Text : String; State : Parser_State; Position, Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Input_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State) and then Position <= Text'Last + 1
         and then Valid_Name_State (Text, Mask_First, Mask_After),
       Post => Boolean_Initializer_Model'Result.After = 0
         or else Boolean_Initializer_Model'Result.After in Position + 1 .. Text'Last + 1;
   function Boolean_Initializer
     (Text : String; State : Parser_State; Position, Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Input_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State) and then Position <= Text'Last + 1
         and then Valid_Name_State (Text, Mask_First, Mask_After),
       Post => (Runtime => Boolean_Initializer'Result.After = 0
         or else Boolean_Initializer'Result.After in Position + 1 .. Text'Last + 1,
         Static => Boolean_Initializer'Result = Boolean_Initializer_Model
           (Text, State, Position, Mask_First, Mask_After, Catalog));

   function Array_Values_Model
     (Text : String; Source_State, Result_State : Parser_State;
      Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;
      Component_Bounds : Scalars.Interval; Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Parser_State
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog) and then Mask_After <= Text'Last + 1
         and then Valid_State (Text, Source_State) and then Valid_State (Text, Result_State)
         and then Position <= Text'Last + 1 and then Parsed <= Length
         and then Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used
         and then Result_State.Array_Names.Used = Source_State.Array_Names.Used + Parsed,
       Post => Valid_State (Text, Array_Values_Model'Result)
         and then (if Array_Values_Model'Result.Position /= 0 then
           Array_Values_Model'Result.Position >= Position
           and then Array_Values_Model'Result =
             (Result_State with delta Position => Array_Values_Model'Result.Position,
               Direct_Callees => Array_Values_Model'Result.Direct_Callees,
               Direct_Uses => Names.With_Validity_Query
                 (Result_State.Direct_Uses, Array_Values_Model'Result.Direct_Uses (Names.Validity_Call)),
               Array_Names => (Result_State.Array_Names with delta
                 Used => Source_State.Array_Names.Used + Length,
                 Values => Array_Values_Model'Result.Array_Names.Values))
           and then (for all Slot in 1 .. Result_State.Array_Names.Used =>
             Array_Values_Model'Result.Array_Names.Values (Slot) =
               Result_State.Array_Names.Values (Slot))
           and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length =>
               not Scalars.Is_Empty (Array_Values_Model'Result.Array_Names.Values (Slot))
               and then Array_Values_Model'Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower
               and then Array_Values_Model'Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper)),
       Subprogram_Variant => (Decreases => Length - Parsed);
   function Array_Values_Model
     (Text : String; Source_State, Result_State : Parser_State;
      Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;
      Component_Bounds : Scalars.Interval; Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Parser_State is
     (if Position = 0 then Invalid_State
      elsif Parsed = Length then (Result_State with delta Position => Position)
      else
        (declare Value : constant Scalar_Expressions.Expression_Result :=
           Integer_Initializer (Text, Source_State, Position, Mask_First, Mask_After, Catalog);
         begin
           (if Value.After = 0 or else Scalars.Is_Empty (Value.Bounds)
              or else Value.Bounds.Lower < Component_Bounds.Lower
              or else Value.Bounds.Upper > Component_Bounds.Upper
            then Invalid_State
            else
              (declare Next_State : constant Parser_State :=
                 Put_Array_Value (Result_State, Value.Bounds, Value.Reads);
                       Next_Position : constant Literal_Position :=
                         (if Parsed + 1 < Length then Take_Token (Text, Value.After, Comma)
                          else Value.After);
               begin Array_Values_Model
                 (Text, Source_State, Next_State, Next_Position, Length, Parsed + 1, Component_Bounds, Mask_First, Mask_After, Catalog)))));

   function Boolean_Array_Values_Model
     (Text : String; Source_State, Result_State : Parser_State;
      Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;
      Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Parser_State
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, Source_State) and then Valid_State (Text, Result_State)
         and then Position <= Text'Last + 1 and then Parsed <= Length
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used
         and then Result_State.Array_Names.Used = Source_State.Array_Names.Used + Parsed,
       Post => Valid_State (Text, Boolean_Array_Values_Model'Result)
         and then (if Boolean_Array_Values_Model'Result.Position /= 0 then
           Boolean_Array_Values_Model'Result.Position >= Position
           and then Boolean_Array_Values_Model'Result =
             (Result_State with delta Position => Boolean_Array_Values_Model'Result.Position,
               Direct_Callees => Boolean_Array_Values_Model'Result.Direct_Callees,
               Direct_Uses => Names.With_Validity_Query
                 (Result_State.Direct_Uses, Boolean_Array_Values_Model'Result.Direct_Uses (Names.Validity_Call)),
               Array_Names => (Result_State.Array_Names with delta
                 Used => Source_State.Array_Names.Used + Length,
                 Values => Boolean_Array_Values_Model'Result.Array_Names.Values))
           and then (for all Slot in 1 .. Result_State.Array_Names.Used =>
             Boolean_Array_Values_Model'Result.Array_Names.Values (Slot) =
               Result_State.Array_Names.Values (Slot))
           and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length =>
               Boolean_Array_Values_Model'Result.Array_Names.Values (Slot) = (0, 0))),
       Subprogram_Variant => (Decreases => Length - Parsed);
   function Boolean_Array_Values_Model
     (Text : String; Source_State, Result_State : Parser_State;
      Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;
      Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Parser_State is
     (if Position = 0 then Invalid_State
      elsif Parsed = Length then (Result_State with delta Position => Position)
      else
        (declare Value : constant Input_Result := Boolean_Initializer_Model
           (Text, Source_State, Position, Mask_First, Mask_After, Catalog);
         begin
           (if Value.After = 0 then Invalid_State
            else
              (declare Next_State : constant Parser_State :=
                 Put_Array_Value (Result_State, (0, 0), Value.Reads);
                       Next_Position : constant Literal_Position :=
                         (if Parsed + 1 < Length then Take_Token (Text, Value.After, Comma)
                          else Value.After);
               begin Boolean_Array_Values_Model
                 (Text, Source_State, Next_State, Next_Position, Length, Parsed + 1, Mask_First, Mask_After, Catalog)))));

   Integer_Type_Word : constant String := "integer";
   Boolean_Type_Word : constant String := "boolean";
   Character_Type_Word : constant String := "character";

   function Array_Declaration_Model
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Array_Declaration_Model'Result)
         and then (Array_Declaration_Model'Result.Position = 0
           or else Array_Declaration_Model'Result.Position > State.Position);
   function Array_Declaration_Model
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State is
     (declare First : constant Literal_Position := Skip_At (Text, State.Position);
              After : constant Literal_Position := Name_After (Text, First);
              Colon_After : constant Literal_Position := Take_Token (Text, After, Colon);
              Constant_After : constant Literal_Position := Take_Token (Text, Colon_After, Constant_Keyword);
              Named_First : constant Literal_Position := Skip_At
                (Text, (if Constant_After /= 0 then Constant_After else Colon_After));
              Named_After : constant Literal_Position := Name_After (Text, Named_First);
              Named_Id : constant Array_Bindings.Type_Count := Array_Type_At (Text, State, Named_First);
              Array_After : constant Literal_Position := Take_Token
                (Text, (if Constant_After /= 0 then Constant_After else Colon_After), Array_Keyword);
              Low : constant Scalar_Expressions.Expression_Result :=
                (if Named_Id /= 0 then (Named_After, Scalars.Singleton
                   (State.Array_Names.Names.Types.Items (Named_Id).Bounds.Lower), 1, True, Scalar_Expressions.No_Reads)
                 else Read_Integer_Expression
                (Text, Take_Token (Text, Array_After, Left_Parenthesis), State.Scalar_Names,
                 Arrays => State.Array_Names.Names, Initials => State.Array_Names.Values, Elaborating => True));
              High : constant Scalar_Expressions.Expression_Result :=
                (if Named_Id /= 0 then (Named_After, Scalars.Singleton
                   (State.Array_Names.Names.Types.Items (Named_Id).Bounds.Upper), 1, True, Scalar_Expressions.No_Reads)
                 else Read_Integer_Expression
                (Text, Take_Token (Text, Low.After, Range_Delimiter), State.Scalar_Names,
                 Arrays => State.Array_Names.Names, Initials => State.Array_Names.Values, Elaborating => True));
              Type_First : constant Literal_Position := (if Named_Id /= 0 then Named_First else
                Skip_At (Text, Take_Token (Text,
                Take_Token (Text, High.After, Right_Parenthesis), Of_Keyword)));
              Integer_Type : constant Scalar_Constraint_Result :=
                (if Named_Id /= 0 then
                   (Named_After, State.Array_Names.Names.Types.Items (Named_Id).Component_Bounds)
                 else Scalar_Type_At (Text, State, Type_First));
              Boolean_Elements : constant Boolean := Integer_Type.After = 0
                and then Take_Token (Text, Type_First, Boolean_Name) /= 0;
              Type_Mark : constant Scalar_Constraint_Result :=
                (if Boolean_Elements then (Take_Token (Text, Type_First, Boolean_Name), Scalars.Full)
                 else Integer_Type);
              Type_After : constant Literal_Position := Type_Mark.After;
              Position : constant Literal_Position := Take_Token (Text,
                Take_Token (Text, Type_After, Assignment), Left_Parenthesis);
      begin
        (if not New_Name_Allowed (Text, State, First, After, Arguments)
           or else (if Boolean_Elements then Name_Is (Text, First, After, Boolean_Type_Word)
                    else Name_Is (Text, First, After, Integer_Type_Word))
           or else (Array_After = 0 and then Named_Id = 0) or else Position = 0
           or else State.Array_Names.Names.Count = Array_Bindings.Max_Bindings
           or else (State.Array_Names.Names.Count > 0 and then
             State.Array_Names.Names.Items (State.Array_Names.Names.Count).View_Slot /= 0)
           or else Low.After = 0 or else High.After = 0 or else not Low.Static or else not High.Static
           or else Scalars.Is_Empty (Low.Bounds) or else Scalars.Is_Empty (High.Bounds)
           or else Low.Bounds.Lower /= Low.Bounds.Upper or else High.Bounds.Lower /= High.Bounds.Upper
           or else Low.Bounds.Lower > High.Bounds.Lower
           or else Scalars.Wide (High.Bounds.Lower) - Scalars.Wide (Low.Bounds.Lower)
             >= Scalars.Wide (Array_Bindings.Max_Elements - State.Array_Names.Used)
           or else Lookup_Name (Text, State.Names, Type_First, Type_After) /= 0
           or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, Type_First, Type_After) /= 0
           or else Array_Bindings.Lookup (Text, State.Array_Names.Names, Type_First, Type_After) /= 0
           or else (Named_Id = 0 and then Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, Type_First, Type_After) /= 0)
           or else Lookup_Boolean (Text, State.Boolean_Names, Type_First, Type_After) /= 0
           or else Functions.Lookup (Text, State.Functions, Type_First, Type_After) /= 0
           or else Procedures.Lookup (Text, State.Procedures, Type_First, Type_After) /= 0
           or else Formal_Hides (Text, State, Type_First, Type_After)
           or else (State.Hiding.Integer_Hidden and then Name_Is (Text, Type_First, Type_After, Integer_Type_Word))
           or else (State.Hiding.Boolean_Hidden and then Name_Is (Text, Type_First, Type_After, Boolean_Type_Word))
           or else (State.Hiding.Character_Hidden and then Name_Is (Text, Type_First, Type_After, Character_Type_Word))
           or else (Boolean_Elements and then
             Lookup_Subtype (Text, State.Subtype_Names, Type_First, Type_After) /= 0)
         then Invalid_State
         else
           (declare Length : constant Array_Bindings.Element_Count := Array_Bindings.Element_Count
              ((Scalars.Wide (High.Bounds.Lower) - Scalars.Wide (Low.Bounds.Lower)) + 1);
                    Choice : constant Scalar_Expressions.Expression_Result :=
                      (if Length = 1 then Read_Integer_Expression
                         (Text, Position, State.Scalar_Names, Arrays => State.Array_Names.Names,
                          Initials => State.Array_Names.Values, Elaborating => True)
                       else Scalar_Expressions.Invalid);
                    Values_First : constant Literal_Position :=
                      (if Length = 1 then Take_Token (Text, Choice.After, Arrow) else Position);
            begin
              (if Length = 1 and then
                 (Values_First = 0 or else not Choice.Static or else Scalars.Is_Empty (Choice.Bounds)
                  or else Choice.Bounds.Lower /= Low.Bounds.Lower
                  or else Choice.Bounds.Upper /= Low.Bounds.Lower)
               then Invalid_State
               else
                 (declare Values : constant Parser_State :=
                    (if Boolean_Elements then Boolean_Array_Values_Model
                       (Text, State, State, Values_First, Length, 0, First, After, Catalog)
                     else Array_Values_Model (Text, State, State, Values_First, Length, 0, Type_Mark.Bounds, First, After, Catalog));
                          Following : constant Literal_Position := Take_Token
                            (Text, Take_Token (Text, Values.Position, Right_Parenthesis), Semicolon);
                  begin
                    (if Values.Position = 0 or else Following <= State.Position then Invalid_State
                     else Add_Array_Binding
                       (Text, Values, First, After, (Low.Bounds.Lower, High.Bounds.Lower),
                        State.Array_Names.Used, Length, Constant_After = 0, Following, Type_Mark.Bounds, Boolean_Elements, Named_Id)))))));

   function Array_Values_At
     (Text : String; Source_State, Result_State : Parser_State;
      Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;
      Component_Bounds : Scalars.Interval; Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog) and then Mask_After <= Text'Last + 1
         and then Valid_State (Text, Source_State) and then Valid_State (Text, Result_State)
         and then Position <= Text'Last + 1 and then Parsed <= Length
         and then Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used
         and then Result_State.Array_Names.Used = Source_State.Array_Names.Used + Parsed,
       Post => (Runtime => Valid_State (Text, Array_Values_At'Result)
         and then (if Array_Values_At'Result.Position /= 0 then
           Array_Values_At'Result.Position >= Position
           and then Array_Values_At'Result =
             (Result_State with delta Position => Array_Values_At'Result.Position,
               Direct_Callees => Array_Values_At'Result.Direct_Callees,
               Direct_Uses => Names.With_Validity_Query
                 (Result_State.Direct_Uses, Array_Values_At'Result.Direct_Uses (Names.Validity_Call)),
               Array_Names => (Result_State.Array_Names with delta
                 Used => Source_State.Array_Names.Used + Length,
                 Values => Array_Values_At'Result.Array_Names.Values))
           and then (for all Slot in 1 .. Result_State.Array_Names.Used =>
             Array_Values_At'Result.Array_Names.Values (Slot) =
               Result_State.Array_Names.Values (Slot))
           and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length =>
               not Scalars.Is_Empty (Array_Values_At'Result.Array_Names.Values (Slot))
               and then Array_Values_At'Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower
               and then Array_Values_At'Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper)),
         Static => Array_Values_At'Result = Array_Values_Model
           (Text, Source_State, Result_State, Position, Length, Parsed, Component_Bounds, Mask_First, Mask_After, Catalog)
         and then Same_Parser_State (Array_Values_At'Result, Array_Values_Model
           (Text, Source_State, Result_State, Position, Length, Parsed, Component_Bounds, Mask_First, Mask_After, Catalog)));
   function Array_Values_At
     (Text : String; Source_State, Result_State : Parser_State;
      Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;
      Component_Bounds : Scalars.Interval; Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Parser_State is
      Result : Parser_State := Result_State;
      Current : Literal_Position := Position;
      Parsed_Count : Array_Bindings.Element_Count := Parsed;
   begin
      if Current = 0 then return Invalid_State; end if;
      while Parsed_Count < Length loop
         pragma Loop_Invariant (Parsed_Count in Parsed .. Length);
         pragma Loop_Invariant (Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used);
         pragma Loop_Invariant (Result.Array_Names.Used = Source_State.Array_Names.Used + Parsed_Count);
         pragma Loop_Invariant (Current in Position .. Text'Last + 1);
         pragma Loop_Invariant (Valid_State (Text, Result));
         pragma Loop_Invariant
           (Result = (Result_State with delta
              Direct_Callees => Result.Direct_Callees,
              Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, Result.Direct_Uses (Names.Validity_Call)),
              Array_Names =>
              (Result_State.Array_Names with delta Used => Result.Array_Names.Used,
                Values => Result.Array_Names.Values)));
         pragma Loop_Invariant
           (for all Slot in 1 .. Result_State.Array_Names.Used =>
             Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot));
         pragma Loop_Invariant
           (for all Slot in Result_State.Array_Names.Used + 1 .. Result.Array_Names.Used =>
               not Scalars.Is_Empty (Result.Array_Names.Values (Slot))
               and then Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower
               and then Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper);
         pragma Loop_Invariant (Static =>
           Array_Values_Model (Text, Source_State, Result_State, Position, Length, Parsed, Component_Bounds, Mask_First, Mask_After, Catalog)
             = Array_Values_Model (Text, Source_State, Result, Current, Length, Parsed_Count, Component_Bounds, Mask_First, Mask_After, Catalog));
         pragma Loop_Invariant (Static => Same_Parser_State
           (Array_Values_Model (Text, Source_State, Result_State, Position, Length, Parsed, Component_Bounds, Mask_First, Mask_After, Catalog),
            Array_Values_Model (Text, Source_State, Result, Current, Length, Parsed_Count, Component_Bounds, Mask_First, Mask_After, Catalog)));
         pragma Loop_Variant (Increases => Parsed_Count);
         declare
            Before : constant Parser_State := Result with Ghost => Static;
            Value : constant Scalar_Expressions.Expression_Result :=
              Integer_Initializer (Text, Source_State, Current, Mask_First, Mask_After, Catalog);
            Tail : constant Parser_State :=
              Array_Values_Model (Text, Source_State, Before, Current, Length, Parsed_Count, Component_Bounds, Mask_First, Mask_After, Catalog)
                with Ghost => Static;
         begin
            pragma Assert (Static => Same_Parser_State (Result, Before));
            if Value.After = 0 or else Scalars.Is_Empty (Value.Bounds)
              or else Value.Bounds.Lower < Component_Bounds.Lower
              or else Value.Bounds.Upper > Component_Bounds.Upper
            then return Invalid_State; end if;
            declare
               Next_State : constant Parser_State :=
                 Put_Array_Value (Before, Value.Bounds, Value.Reads) with Ghost => Static;
               Next_Position : constant Literal_Position :=
                 (if Parsed_Count + 1 < Length then Take_Token (Text, Value.After, Comma)
                  else Value.After) with Ghost => Static;
               Next_Parsed : constant Array_Bindings.Element_Count := Parsed_Count + 1
                 with Ghost => Static;
            begin
               pragma Assert (Static => Tail =
                 Array_Values_Model (Text, Source_State, Next_State, Next_Position, Length, Next_Parsed, Component_Bounds, Mask_First, Mask_After, Catalog));
               Parsed_Count := Parsed_Count + 1;
               Result := Put_Array_Value (Result, Value.Bounds, Value.Reads);
               Current := Value.After;
               if Parsed_Count < Length then
                  Current := Take_Token (Text, Current, Comma);
                  if Current = 0 then return Invalid_State; end if;
               end if;
               pragma Assert (Static => Result = Next_State
                 and then Current = Next_Position and then Parsed_Count = Next_Parsed);
               pragma Assert (Static => Same_Parser_State (Result, Next_State));
               pragma Assert (Static => Tail =
                 Array_Values_Model (Text, Source_State, Result, Current, Length, Parsed_Count, Component_Bounds, Mask_First, Mask_After, Catalog));
            end;
         end;
      end loop;
      declare
         Completed : constant Parser_State :=
           Array_Values_Model (Text, Source_State, Result, Current, Length, Parsed_Count, Component_Bounds, Mask_First, Mask_After, Catalog)
             with Ghost => Static;
      begin
         pragma Assert (Static => Completed = (Result with delta Position => Current));
      end;
      return (Result with delta Position => Current);
   end Array_Values_At;

   procedure Lemma_Boolean_Array_Values_Step
     (Text : String; Source_State, Result_State : Parser_State;
      Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;
      Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog;
      Value : Input_Result)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, Source_State) and then Valid_State (Text, Result_State)
         and then Position in 1 .. Text'Last + 1 and then Parsed < Length
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used
         and then Result_State.Array_Names.Used = Source_State.Array_Names.Used + Parsed
         and then Value = Boolean_Initializer_Model
           (Text, Source_State, Position, Mask_First, Mask_After, Catalog),
       Post =>
         (declare Expected : constant Parser_State :=
            (if Value.After = 0 then Invalid_State
             else Boolean_Array_Values_Model
               (Text, Source_State, Put_Array_Value (Result_State, (0, 0), Value.Reads),
                (if Parsed + 1 < Length then Take_Token (Text, Value.After, Comma)
                 else Value.After),
                Length, Parsed + 1, Mask_First, Mask_After, Catalog));
          begin Boolean_Array_Values_Model
            (Text, Source_State, Result_State, Position, Length, Parsed,
             Mask_First, Mask_After, Catalog) = Expected
            and then Same_Parser_State
              (Boolean_Array_Values_Model
                 (Text, Source_State, Result_State, Position, Length, Parsed,
                  Mask_First, Mask_After, Catalog), Expected))
   is
      Model_Value : constant Input_Result := Boolean_Initializer_Model
        (Text, Source_State, Position, Mask_First, Mask_After, Catalog);
      Tail : constant Parser_State := Boolean_Array_Values_Model
        (Text, Source_State, Result_State, Position, Length, Parsed,
         Mask_First, Mask_After, Catalog);
   begin
      if Value.After = 0 then
         Lemma_Parser_State_Same (Tail, Invalid_State);
      else
         declare
            Next_State : constant Parser_State :=
              Put_Array_Value (Result_State, (0, 0), Value.Reads);
            Model_Next_State : constant Parser_State :=
              Put_Array_Value (Result_State, (0, 0), Model_Value.Reads);
            Next_Position : constant Literal_Position :=
              (if Parsed + 1 < Length then Take_Token (Text, Value.After, Comma)
               else Value.After);
         begin
            --  The executable initializer's checked result equality supplies
            --  every read-effect cell used by this exact model successor.
            pragma Assert (Static => Value.After = Model_Value.After);
            pragma Assert (Static => Value.Reads = Model_Value.Reads);
            Lemma_Parser_State_Same (Next_State, Model_Next_State);
            Lemma_Parser_State_Same
              (Tail, Boolean_Array_Values_Model
                 (Text, Source_State, Next_State, Next_Position, Length, Parsed + 1,
                  Mask_First, Mask_After, Catalog));
         end;
      end if;
   end Lemma_Boolean_Array_Values_Step;

   function Boolean_Array_Values_At
     (Text : String; Source_State, Result_State : Parser_State;
      Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;
      Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, Source_State) and then Valid_State (Text, Result_State)
         and then Position <= Text'Last + 1 and then Parsed <= Length
         and then Valid_Name_State (Text, Mask_First, Mask_After)
         and then Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used
         and then Result_State.Array_Names.Used = Source_State.Array_Names.Used + Parsed,
       Post => (Runtime => Valid_State (Text, Boolean_Array_Values_At'Result)
         and then (if Boolean_Array_Values_At'Result.Position /= 0 then
           Boolean_Array_Values_At'Result.Position >= Position
           and then Boolean_Array_Values_At'Result =
             (Result_State with delta Position => Boolean_Array_Values_At'Result.Position,
               Direct_Callees => Boolean_Array_Values_At'Result.Direct_Callees,
               Direct_Uses => Names.With_Validity_Query
                 (Result_State.Direct_Uses, Boolean_Array_Values_At'Result.Direct_Uses (Names.Validity_Call)),
               Array_Names => (Result_State.Array_Names with delta
                 Used => Source_State.Array_Names.Used + Length,
                 Values => Boolean_Array_Values_At'Result.Array_Names.Values))
           and then (for all Slot in 1 .. Result_State.Array_Names.Used =>
             Boolean_Array_Values_At'Result.Array_Names.Values (Slot) =
               Result_State.Array_Names.Values (Slot))
           and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length =>
               Boolean_Array_Values_At'Result.Array_Names.Values (Slot) = (0, 0))),
         Static => Boolean_Array_Values_At'Result = Boolean_Array_Values_Model
           (Text, Source_State, Result_State, Position, Length, Parsed, Mask_First, Mask_After, Catalog)
         and then Same_Parser_State (Boolean_Array_Values_At'Result, Boolean_Array_Values_Model
           (Text, Source_State, Result_State, Position, Length, Parsed, Mask_First, Mask_After, Catalog)));
   function Boolean_Array_Values_At
     (Text : String; Source_State, Result_State : Parser_State;
      Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;
      Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Parser_State is
      Result : Parser_State := Result_State;
      Current : Literal_Position := Position;
      Parsed_Count : Array_Bindings.Element_Count := Parsed;
   begin
      if Current = 0 then
         Lemma_Parser_State_Equality
           (Invalid_State, Boolean_Array_Values_Model
              (Text, Source_State, Result_State, Position, Length, Parsed,
               Mask_First, Mask_After, Catalog));
         return Invalid_State;
      end if;
      while Parsed_Count < Length loop
         pragma Loop_Invariant (Parsed_Count in Parsed .. Length);
         pragma Loop_Invariant (Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used);
         pragma Loop_Invariant (Result.Array_Names.Used = Source_State.Array_Names.Used + Parsed_Count);
         pragma Loop_Invariant (Current in Position .. Text'Last + 1);
         pragma Loop_Invariant (Valid_State (Text, Result));
         pragma Loop_Invariant
           (Result = (Result_State with delta
              Direct_Callees => Result.Direct_Callees,
              Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, Result.Direct_Uses (Names.Validity_Call)),
              Array_Names =>
              (Result_State.Array_Names with delta Used => Result.Array_Names.Used,
                Values => Result.Array_Names.Values)));
         pragma Loop_Invariant
           (for all Slot in 1 .. Result_State.Array_Names.Used =>
             Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot));
         pragma Loop_Invariant
           (for all Slot in Result_State.Array_Names.Used + 1 .. Result.Array_Names.Used =>
               Result.Array_Names.Values (Slot) = (0, 0));
         pragma Loop_Invariant (Static =>
           Boolean_Array_Values_Model (Text, Source_State, Result_State, Position, Length, Parsed, Mask_First, Mask_After, Catalog)
             = Boolean_Array_Values_Model (Text, Source_State, Result, Current, Length, Parsed_Count, Mask_First, Mask_After, Catalog));
         pragma Loop_Invariant (Static => Same_Parser_State
           (Boolean_Array_Values_Model (Text, Source_State, Result_State, Position, Length, Parsed, Mask_First, Mask_After, Catalog),
            Boolean_Array_Values_Model (Text, Source_State, Result, Current, Length, Parsed_Count, Mask_First, Mask_After, Catalog)));
         pragma Loop_Variant (Increases => Parsed_Count);
         declare
            Before : constant Parser_State := Result with Ghost => Static;
            Value : constant Input_Result := Boolean_Initializer
              (Text, Source_State, Current, Mask_First, Mask_After, Catalog);
            Tail : constant Parser_State :=
              Boolean_Array_Values_Model (Text, Source_State, Before, Current, Length, Parsed_Count, Mask_First, Mask_After, Catalog)
                with Ghost => Static;
         begin
            pragma Assert (Static => Same_Parser_State (Result, Before));
            Lemma_Boolean_Array_Values_Step
              (Text, Source_State, Before, Current, Length, Parsed_Count,
               Mask_First, Mask_After, Catalog, Value);
            if Value.After = 0 then
               Lemma_Parser_State_Equality
                 (Invalid_State, Boolean_Array_Values_Model
                    (Text, Source_State, Result_State, Position, Length, Parsed,
                     Mask_First, Mask_After, Catalog));
               return Invalid_State;
            end if;
            declare
               Next_State : constant Parser_State :=
                 Put_Array_Value (Before, (0, 0), Value.Reads) with Ghost => Static;
               Next_Position : constant Literal_Position :=
                 (if Parsed_Count + 1 < Length then Take_Token (Text, Value.After, Comma)
                  else Value.After) with Ghost => Static;
               Next_Parsed : constant Array_Bindings.Element_Count := Parsed_Count + 1
                 with Ghost => Static;
            begin
               pragma Assert (Static => Tail =
                 Boolean_Array_Values_Model (Text, Source_State, Next_State, Next_Position, Length, Next_Parsed, Mask_First, Mask_After, Catalog));
               Parsed_Count := Parsed_Count + 1;
               Result := Put_Array_Value (Result, (0, 0), Value.Reads);
               Current := Value.After;
               if Parsed_Count < Length then
                  Current := Take_Token (Text, Current, Comma);
                  if Current = 0 then
                     Lemma_Parser_State_Equality
                       (Invalid_State, Boolean_Array_Values_Model
                          (Text, Source_State, Result_State, Position, Length, Parsed,
                           Mask_First, Mask_After, Catalog));
                     return Invalid_State;
                  end if;
               end if;
               pragma Assert (Static => Result = Next_State
                 and then Current = Next_Position and then Parsed_Count = Next_Parsed);
               pragma Assert (Static => Same_Parser_State (Result, Next_State));
               pragma Assert (Static => Tail =
                 Boolean_Array_Values_Model (Text, Source_State, Result, Current, Length, Parsed_Count, Mask_First, Mask_After, Catalog));
               Lemma_Parser_State_Same
                 (Boolean_Array_Values_Model
                    (Text, Source_State, Result_State, Position, Length, Parsed,
                     Mask_First, Mask_After, Catalog),
                  Boolean_Array_Values_Model
                    (Text, Source_State, Result, Current, Length, Parsed_Count,
                     Mask_First, Mask_After, Catalog));
            end;
         end;
      end loop;
      declare
         Completed : constant Parser_State :=
           Boolean_Array_Values_Model (Text, Source_State, Result, Current, Length, Parsed_Count, Mask_First, Mask_After, Catalog)
             with Ghost => Static;
      begin
         return Final_State : constant Parser_State :=
           (Result with delta Position => Current)
         do
            pragma Assert (Static => Completed = Final_State);
            pragma Assert (Static => Valid_State (Text, Final_State));
            Lemma_Parser_State_Same (Completed, Final_State);
            Lemma_Parser_State_Equality
              (Final_State,
               Boolean_Array_Values_Model
                 (Text, Source_State, Result_State, Position, Length, Parsed,
                  Mask_First, Mask_After, Catalog));
         end return;
      end;
   end Boolean_Array_Values_At;

   function Array_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State),
       Post => (Runtime => Valid_State (Text, Array_Declaration_At'Result)
         and then (Array_Declaration_At'Result.Position = 0
           or else Array_Declaration_At'Result.Position > State.Position),
         Static => Array_Declaration_At'Result = Array_Declaration_Model (Text, State, Arguments, Catalog));
   function Array_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State is
      Result : constant Parser_State :=
     (declare First : constant Literal_Position := Skip_At (Text, State.Position);
              After : constant Literal_Position := Name_After (Text, First);
              Colon_After : constant Literal_Position := Take_Token (Text, After, Colon);
              Constant_After : constant Literal_Position := Take_Token (Text, Colon_After, Constant_Keyword);
              Named_First : constant Literal_Position := Skip_At
                (Text, (if Constant_After /= 0 then Constant_After else Colon_After));
              Named_After : constant Literal_Position := Name_After (Text, Named_First);
              Named_Id : constant Array_Bindings.Type_Count := Array_Type_At (Text, State, Named_First);
              Array_After : constant Literal_Position := Take_Token
                (Text, (if Constant_After /= 0 then Constant_After else Colon_After), Array_Keyword);
              Low : constant Scalar_Expressions.Expression_Result :=
                (if Named_Id /= 0 then (Named_After, Scalars.Singleton
                   (State.Array_Names.Names.Types.Items (Named_Id).Bounds.Lower), 1, True, Scalar_Expressions.No_Reads)
                 else Read_Integer_Expression
                (Text, Take_Token (Text, Array_After, Left_Parenthesis), State.Scalar_Names,
                 Arrays => State.Array_Names.Names, Initials => State.Array_Names.Values, Elaborating => True));
              High : constant Scalar_Expressions.Expression_Result :=
                (if Named_Id /= 0 then (Named_After, Scalars.Singleton
                   (State.Array_Names.Names.Types.Items (Named_Id).Bounds.Upper), 1, True, Scalar_Expressions.No_Reads)
                 else Read_Integer_Expression
                (Text, Take_Token (Text, Low.After, Range_Delimiter), State.Scalar_Names,
                 Arrays => State.Array_Names.Names, Initials => State.Array_Names.Values, Elaborating => True));
              Type_First : constant Literal_Position := (if Named_Id /= 0 then Named_First else
                Skip_At (Text, Take_Token (Text,
                Take_Token (Text, High.After, Right_Parenthesis), Of_Keyword)));
              Integer_Type : constant Scalar_Constraint_Result :=
                (if Named_Id /= 0 then
                   (Named_After, State.Array_Names.Names.Types.Items (Named_Id).Component_Bounds)
                 else Scalar_Type_At (Text, State, Type_First));
              Boolean_Elements : constant Boolean := Integer_Type.After = 0
                and then Take_Token (Text, Type_First, Boolean_Name) /= 0;
              Type_Mark : constant Scalar_Constraint_Result :=
                (if Boolean_Elements then (Take_Token (Text, Type_First, Boolean_Name), Scalars.Full)
                 else Integer_Type);
              Type_After : constant Literal_Position := Type_Mark.After;
              Position : constant Literal_Position := Take_Token (Text,
                Take_Token (Text, Type_After, Assignment), Left_Parenthesis);
      begin
        (if not New_Name_Allowed (Text, State, First, After, Arguments)
           or else (if Boolean_Elements then Name_Is (Text, First, After, Boolean_Type_Word)
                    else Name_Is (Text, First, After, Integer_Type_Word))
           or else (Array_After = 0 and then Named_Id = 0) or else Position = 0
           or else State.Array_Names.Names.Count = Array_Bindings.Max_Bindings
           or else (State.Array_Names.Names.Count > 0 and then
             State.Array_Names.Names.Items (State.Array_Names.Names.Count).View_Slot /= 0)
           or else Low.After = 0 or else High.After = 0 or else not Low.Static or else not High.Static
           or else Scalars.Is_Empty (Low.Bounds) or else Scalars.Is_Empty (High.Bounds)
           or else Low.Bounds.Lower /= Low.Bounds.Upper or else High.Bounds.Lower /= High.Bounds.Upper
           or else Low.Bounds.Lower > High.Bounds.Lower
           or else Scalars.Wide (High.Bounds.Lower) - Scalars.Wide (Low.Bounds.Lower)
             >= Scalars.Wide (Array_Bindings.Max_Elements - State.Array_Names.Used)
           or else Lookup_Name (Text, State.Names, Type_First, Type_After) /= 0
           or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, Type_First, Type_After) /= 0
           or else Array_Bindings.Lookup (Text, State.Array_Names.Names, Type_First, Type_After) /= 0
           or else (Named_Id = 0 and then Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, Type_First, Type_After) /= 0)
           or else Lookup_Boolean (Text, State.Boolean_Names, Type_First, Type_After) /= 0
           or else Functions.Lookup (Text, State.Functions, Type_First, Type_After) /= 0
           or else Procedures.Lookup (Text, State.Procedures, Type_First, Type_After) /= 0
           or else Formal_Hides (Text, State, Type_First, Type_After)
           or else (State.Hiding.Integer_Hidden and then Name_Is (Text, Type_First, Type_After, Integer_Type_Word))
           or else (State.Hiding.Boolean_Hidden and then Name_Is (Text, Type_First, Type_After, Boolean_Type_Word))
           or else (State.Hiding.Character_Hidden and then Name_Is (Text, Type_First, Type_After, Character_Type_Word))
           or else (Boolean_Elements and then
             Lookup_Subtype (Text, State.Subtype_Names, Type_First, Type_After) /= 0)
         then Invalid_State
         else
           (declare Length : constant Array_Bindings.Element_Count := Array_Bindings.Element_Count
              ((Scalars.Wide (High.Bounds.Lower) - Scalars.Wide (Low.Bounds.Lower)) + 1);
                    Choice : constant Scalar_Expressions.Expression_Result :=
                      (if Length = 1 then Read_Integer_Expression
                         (Text, Position, State.Scalar_Names, Arrays => State.Array_Names.Names,
                          Initials => State.Array_Names.Values, Elaborating => True)
                       else Scalar_Expressions.Invalid);
                    Values_First : constant Literal_Position :=
                      (if Length = 1 then Take_Token (Text, Choice.After, Arrow) else Position);
            begin
              (if Length = 1 and then
                 (Values_First = 0 or else not Choice.Static or else Scalars.Is_Empty (Choice.Bounds)
                  or else Choice.Bounds.Lower /= Low.Bounds.Lower
                  or else Choice.Bounds.Upper /= Low.Bounds.Lower)
               then Invalid_State
               else
                 (declare Values : constant Parser_State :=
                    (if Boolean_Elements then Boolean_Array_Values_At
                       (Text, State, State, Values_First, Length, 0, First, After, Catalog)
                     else Array_Values_At (Text, State, State, Values_First, Length, 0, Type_Mark.Bounds, First, After, Catalog));
                          Following : constant Literal_Position := Take_Token
                            (Text, Take_Token (Text, Values.Position, Right_Parenthesis), Semicolon);
                  begin
                    (if Values.Position = 0 or else Following <= State.Position then Invalid_State
                     else Add_Array_Binding
                       (Text, Values, First, After, (Low.Bounds.Lower, High.Bounds.Lower),
                        State.Array_Names.Used, Length, Constant_After = 0, Following, Type_Mark.Bounds, Boolean_Elements, Named_Id)))))));
      Model_State : constant Parser_State :=
        Array_Declaration_Model (Text, State, Arguments, Catalog) with Ghost => Static;
   begin
      pragma Assert (Static => Same_Parser_State (Result, Model_State));
      Lemma_Parser_State_Equality (Result, Model_State);
      return Result;
   end Array_Declaration_At;

   function Boolean_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Boolean_Declaration_At'Result)
         and then (Boolean_Declaration_At'Result.Position = 0
           or else (Boolean_Declaration_At'Result.Position > State.Position
             and then Boolean_Declaration_At'Result.Functions = State.Functions
             and then Boolean_Declaration_At'Result.Procedures = State.Procedures
             and then Boolean_Declaration_At'Result.First_Procedure_Parameter = State.First_Procedure_Parameter
             and then Boolean_Declaration_At'Result.First_Parameter = State.First_Parameter
             and then Boolean_Declaration_At'Result.Pure = State.Pure));

   function Function_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Function_Declaration_At'Result)
         and then (Function_Declaration_At'Result.Position = 0
           or else Function_Declaration_At'Result.Position > State.Position);

   function Procedure_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Procedure_Declaration_At'Result)
         and then (Procedure_Declaration_At'Result.Position = 0
           or else Procedure_Declaration_At'Result.Position > State.Position);

   function Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Library_Info : Packages.Metadata := Packages.Empty_Metadata) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State) and then Library_Info.Completed <= Library_Info.Routine_Count,
       Post => Valid_State (Text, Declaration_At'Result)
         and then (Declaration_At'Result.Position = 0
           or else Declaration_At'Result.Position > State.Position);
   function Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Library_Info : Packages.Metadata := Packages.Empty_Metadata) return Parser_State is
     (declare Catalog : constant Function_Catalog := Main_Catalog (State, Library_Info);
              Function_State : constant Parser_State := Function_Declaration_At (Text, State, Arguments);
              Procedure_State : constant Parser_State := Procedure_Declaration_At (Text, State, Arguments);
              Array_Type_State : constant Parser_State := Array_Type_Declaration_At (Text, State, Arguments);
              Subtype_State : constant Parser_State := Subtype_Declaration_At (Text, State, Arguments);
              Scalar_State : constant Parser_State := Scalar_Declaration_At (Text, State, Arguments, Catalog);
              Array_State : constant Parser_State := Array_Declaration_At (Text, State, Arguments, Catalog);
              Boolean_State : constant Parser_State := Boolean_Declaration_At (Text, State, Arguments, Catalog);
              Character_State : constant Parser_State := Character_Declaration_At (Text, State, Arguments, Catalog);
      begin (if Function_State.Position /= 0 then Function_State
             elsif Procedure_State.Position /= 0 then Procedure_State
             elsif Array_Type_State.Position /= 0 then Array_Type_State
             elsif Subtype_State.Position /= 0 then Subtype_State
             elsif Scalar_State.Position /= 0 then Scalar_State
             elsif Array_State.Position /= 0 then Array_State
             elsif Boolean_State.Position /= 0 then Boolean_State
             elsif Character_State.Position /= 0 then Character_State
             else String_Declaration_At (Text, State, Arguments, Catalog)));

   function Argument_At (Text : String; State : Parser_State) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Argument_At'Result);
   function Argument_At (Text : String; State : Parser_State) return Parser_State is
     (declare First : constant Literal_Position := Skip_At (Text, State.Position);
              After : constant Literal_Position := Name_After (Text, First);
              Start : constant Literal_Position := Take_Token (Text,
                Take_Token (Text, Take_Token (Text, Take_Token (Text, After, Colon),
                  Constant_Keyword), String_Name), Assignment);
              Hidden : constant Boolean := First /= 0 and then After > First
                and then Take_Token (Text, First, First_Or_Default_Name) = After;
              Prefix : constant Literal_Position := Names.Association_After (Text,
                Take_Token (Text, Names.Operation_After
                  (Text, Start, Names.Argument_Call, Hidden, State.Context_First,
                   State.Package_First, State.Package_After), Left_Parenthesis), True);
              Default_Value : constant Value_Result := Literal_At (Text, Skip_At (Text, Prefix));
              Following : constant Literal_Position := Take_Token (Text,
                Take_Token (Text, Default_Value.After, Right_Parenthesis), Semicolon);
      begin
        (if not New_Name_Allowed (Text, State, First, After, True)
           or else Following = 0 or else State.Names.Count /= 0
         then Invalid_State
         else (Add_Binding (State, First, After,
           (After => Following, Value_First => 0, Minimum_Length => 0, Static_Length => 0,
            Dynamic_Seen => True, Nonliteral_Seen => True, Empty_Value => False, Reference => 0,
            Operands => 1, First_Index => Scalars.Singleton (1), Last_Index => (0, Max_Source_Length),
            Reads => Scalar_Expressions.No_Reads), False, Following)
           with delta Dynamic_First => First, Dynamic_After => After,
             Direct_Uses => (State.Direct_Uses with delta Names.Argument_Call => True))));

   function Declarations_At
     (Text : String; State : Parser_State; Arguments : Boolean; Library_Info : Packages.Metadata := Packages.Empty_Metadata) return Parser_State
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State) and then Library_Info.Completed <= Library_Info.Routine_Count,
       Post => Valid_State (Text, Declarations_At'Result),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position);
   function Declarations_At
     (Text : String; State : Parser_State; Arguments : Boolean; Library_Info : Packages.Metadata := Packages.Empty_Metadata) return Parser_State is
     (if State.Position = 0 then Invalid_State
      elsif Take_Token (Text, State.Position, Begin_Keyword) /= 0 then State
      elsif Declaration_At (Text, State, Arguments, Library_Info).Position = 0 then Invalid_State
      else Declarations_At (Text, Declaration_At (Text, State, Arguments, Library_Info), Arguments, Library_Info));

   function Read_Declarations
     (Text : String; State : Parser_State; Arguments : Boolean; Library_Info : Packages.Metadata := Packages.Empty_Metadata) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State) and then Library_Info.Completed <= Library_Info.Routine_Count,
       Post => (Static => Valid_State (Text, Read_Declarations'Result)
         and then ( Read_Declarations'Result = Declarations_At (Text, State, Arguments, Library_Info)));
   function Read_Declarations
     (Text : String; State : Parser_State; Arguments : Boolean; Library_Info : Packages.Metadata := Packages.Empty_Metadata) return Parser_State is
      Result : Parser_State := State;
   begin
      while Result.Position /= 0 loop
         pragma Loop_Invariant (Valid_State (Text, Result));
         pragma Loop_Invariant (Static =>
           Declarations_At (Text, State, Arguments, Library_Info) = Declarations_At (Text, Result, Arguments, Library_Info));
         pragma Loop_Variant (Increases => Result.Position);
         if Take_Token (Text, Result.Position, Begin_Keyword) /= 0 then return Result; end if;
         Result := Declaration_At (Text, Result, Arguments, Library_Info);
      end loop;
      return Invalid_State;
   end Read_Declarations;

   function Target_At
     (Text : String; State : Parser_State; Same_Target : Boolean) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Target_At'Result);
   function Target_At
     (Text : String; State : Parser_State; Same_Target : Boolean) return Parser_State is
     (declare First : constant Literal_Position := Skip_At (Text, State.Position);
              After : constant Literal_Position := Name_After (Text, First);
              Index : constant Binding_Count := Lookup_Name (Text, State.Names, First, After);
      begin
        (if Index = 0
           or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, First, After) /= 0
           or else not State.Names.Items (Index).Mutable
           or else (Same_Target and then Index /= State.Target)
         then Invalid_State
         else (State with delta Position => After, Target => Index)));

   function Dynamic_At (Text : String; State : Parser_State) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Dynamic_At'Result);
   function Dynamic_At (Text : String; State : Parser_State) return Parser_State is
     (declare First : constant Literal_Position := Skip_At (Text, State.Position);
              After : constant Literal_Position := Name_After (Text, First);
      begin
        (if First = 0 or else After = 0 or else State.Dynamic_First = 0
           or else not Equal_Name (Text, State.Dynamic_First, State.Dynamic_After, First, After)
         then Invalid_State else (State with delta Position => After)));

   function Assignment_At (Text : String; State : Parser_State) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Assignment_At'Result);
   function Assignment_At (Text : String; State : Parser_State) return Parser_State is
     (declare Value : constant Expression_Result := Expression_At (Text, State.Position, State.Names, State.Scalar_Names, Arrays => State.Array_Names.Names,
           Initials => State.Array_Names.Values, Elaborating => True, Context_First => State.Context_First);
      begin
        (if not Fits (Value, State.Capacity) or else State.Target = 0
           or else State.Names.Items (State.Target).Is_Character
           or else Value.Empty_Value or else Value.Minimum_Length /= Value.Static_Length
           or else Value.Static_Length /= State.Names.Items (State.Target).Static_Length
           or else Value.Dynamic_Count /=
             (if State.Names.Items (State.Target).Dynamic then 1 else 0)
         then Invalid_State else (State with delta Position => Value.After)));

   function Output_At (Text : String; State : Parser_State) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Output_At'Result);
   function Output_At (Text : String; State : Parser_State) return Parser_State is
     (declare Value : constant Expression_Result := Expression_At (Text, State.Position, State.Names, State.Scalar_Names, Arrays => State.Array_Names.Names,
           Initials => State.Array_Names.Values, Elaborating => True, Context_First => State.Context_First);
      begin
        (if not Fits (Value, State.Capacity)
         then Invalid_State else (State with delta Position => Value.After)));

   function Comparison_At (Text : String; State : Parser_State) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Comparison_At'Result);
   function Comparison_At (Text : String; State : Parser_State) return Parser_State is
     (declare Left : constant Expression_Result := Expression_At (Text, State.Position, State.Names, State.Scalar_Names, Arrays => State.Array_Names.Names,
           Initials => State.Array_Names.Values, Elaborating => True, Context_First => State.Context_First);
              Right : constant Expression_Result := Expression_At
                (Text, Take_Token (Text, Left.After, Equal), State.Names, State.Scalar_Names, Arrays => State.Array_Names.Names,
           Initials => State.Array_Names.Values, Elaborating => True, Context_First => State.Context_First);
      begin
        (if not Fits (Left, State.Capacity) or else not Fits (Right, State.Capacity)
           or else not (Left.Named_Seen or else Right.Named_Seen)
         then Invalid_State else (State with delta Position => Right.After)));

   function Capacity_At (Text : String; State : Parser_State) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => (Static => Valid_State (Text, Capacity_At'Result)
         and then Capacity_At'Result =
           (if State.Position = 0 then Invalid_State
            elsif Decimal_At (Text, Trivia_End (Text, State.Position)).After = 0
            then Invalid_State
            else (State with delta
              Position => Decimal_At (Text, Trivia_End (Text, State.Position)).After,
              Capacity => Decimal_At (Text, Trivia_End (Text, State.Position)).Value)));
   function Capacity_At (Text : String; State : Parser_State) return Parser_State is
      Position : constant Literal_Position := Skip_At (Text, State.Position);
      Value : Decimal_Result;
   begin
      if Position = 0 then return Invalid_State; end if;
      Value := Read_Capacity (Text, Position);
      if Value.After = 0 then return Invalid_State; end if;
      return (State with delta Position => Value.After, Capacity => Value.Value);
   end Capacity_At;

   function Step
     (Text : String; Form : Form_Kind; Token : Token_Kind; State : Parser_State)
      return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Step'Result);
   function Step
     (Text : String; Form : Form_Kind; Token : Token_Kind; State : Parser_State)
      return Parser_State is
     (if State.Position = 0 then Invalid_State
      elsif Token = Context_Clauses then
        (State with delta Position => Names.Context_After (Text, Is_Argument_Form (Form)))
      elsif Token = Argument_Declaration then Argument_At (Text, State)
      elsif Token = Declarations then Read_Declarations (Text, State, Is_Argument_Form (Form))
      elsif Token = Assignment_Target then Target_At (Text, State, False)
      elsif Token = Target_Reference then Target_At (Text, State, True)
      elsif Token = Dynamic_Reference then Dynamic_At (Text, State)
      elsif Token = Assignment_Value then Assignment_At (Text, State)
      elsif Token = Output_Expression then Output_At (Text, State)
      elsif Token = Comparison_Expression then Comparison_At (Text, State)
      elsif Token = Capacity_Literal then Capacity_At (Text, State)
      elsif Token = String_Literal then
        (State with delta Position => Literal_At (Text, Skip_At (Text, State.Position)).After)
      else (State with delta Position => Take_Token (Text, State.Position, Token)));

   --  A scan records syntactic effects alongside unchanged binding shapes.
   --  Flags accumulate across both arms; they select report policy, not runtime
   --  execution. Sequential statement tails are iterative; nested control flow
   --  retains only its active scalar identities and shares immutable metadata.
   type Scan_Result is record
      State : Parser_State;
      Assigned, Output : Boolean;
   end record;
   Initial_Scan : constant Scan_Result :=
     (State => Initial_State, Assigned => False, Output => False);
   Invalid_Scan : constant Scan_Result :=
     (State => Invalid_State, Assigned => False, Output => False);

   --  Metadata stays immutable; only active scalar intervals travel with paths.
   type Body_Scan (Count : Scalar_Expressions.Binding_Count) is record
      Facts : Scalar_Flow (Count);
      Position : Literal_Position;
      Target : Binding_Count;
      Capacity : Capacity_Value;
      Assigned, Output : Boolean;
      Reads : Scalar_Expressions.Read_Effect := Scalar_Expressions.No_Reads;
      Writes : Packages.State_Set := Packages.Empty_State_Set;
      Direct_Uses, Called_Uses : Names.Operation_Set := Names.No_Operations;
      Output_On_Invalid : Boolean := False;
   end record;
   type Body_Stop is (End_Only, Else_Only, Arm_Boundary, Return_Only);

   function Context_Of (Scan : Scan_Result; Procedure_Effects : Boolean := False) return Body_Context is
     (Context_First => Scan.State.Context_First,
      Package_First => Scan.State.Package_First, Package_After => Scan.State.Package_After,
      Names => Scan.State.Names,
      Scalar_Names => Scalar_Expressions.Body_Environment (Scan.State.Scalar_Names),
      Array_Names => Scan.State.Array_Names.Names,
      Subtype_Hiding => Names.Union (Scan.State.Subtype_Names.Hidden_Calls, Scan.State.Hiding.Hidden_Calls),
      IO_Hidden => Scan.State.Hiding.IO_Hidden, Arguments_Hidden => Scan.State.Hiding.Arguments_Hidden,
      Procedure_Effects => Procedure_Effects,
      Boolean_Names => Scan.State.Boolean_Names,
      True_Hidden => Scan.State.Subtype_Names.True_Hidden or Scan.State.Hiding.True_Hidden,
      False_Hidden => Scan.State.Subtype_Names.False_Hidden or Scan.State.Hiding.False_Hidden,
      Pure => Scan.State.Pure, Integer_Hidden => Scan.State.Hiding.Integer_Hidden,
      Elaborating => False, Mask_First => 0, Mask_After => 0,
      Declaration_Count => Scan.State.Scalar_Names.Count,
      Dynamic_First => Scan.State.Dynamic_First,
      Dynamic_After => Scan.State.Dynamic_After);
   function Initialization_Context
     (State : Parser_State; First, After : Literal_Position) return Body_Context is
     ((Context_Of ((State, False, False)) with delta Scalar_Names => State.Scalar_Names,
       Elaborating => True, Mask_First => (if First > 0 and then After > First then First else 0),
       Mask_After => (if First > 0 and then After > First then After else 0)));

   function Initial_Flow (Context : Body_Context) return Scalar_Flow is
      Result : Scalar_Flow (Context.Scalar_Names.Count);
   begin
      Result.Path := Paths.Initial (Context.Dynamic_First /= 0 or Context.Procedure_Effects);
      Result.Values := (others => Scalars.Empty);
      for Index in Result.Values'Range loop
         pragma Loop_Invariant
           (Static => (for all Done in Result.Values'First .. Index - 1 =>
             Result.Values (Done) = Context.Scalar_Names.Items (Done).Bounds));
         Result.Values (Index) := Context.Scalar_Names.Items (Index).Bounds;
      end loop;
      return Result;
   end Initial_Flow;
   function Body_Of_Model (Scan : Scan_Result; Procedure_Effects : Boolean := False) return Body_Scan is
     (Count => Scan.State.Scalar_Names.Count,
      Facts => Initial_Flow (Context_Of (Scan, Procedure_Effects)),
      Position => Scan.State.Position, Target => Scan.State.Target,
      Capacity => Scan.State.Capacity, Assigned => Scan.Assigned, Output => Scan.Output,
      Reads => Scalar_Expressions.No_Reads, Writes => Packages.Empty_State_Set,
      Direct_Uses => Names.No_Operations, Called_Uses => Names.No_Operations, Output_On_Invalid => False)
     with Ghost => Static;
   function Body_Of (Scan : Scan_Result; Procedure_Effects : Boolean := False) return Body_Scan
     with Global => null,
       Post => (Static => Body_Of'Result = Body_Of_Model (Scan, Procedure_Effects)
         and then Body_Of'Result.Facts.Count = Context_Of (Scan).Scalar_Names.Count
         and then (for all Index in Body_Of'Result.Facts.Values'Range =>
           Body_Of'Result.Facts.Values (Index) =
             Context_Of (Scan).Scalar_Names.Items (Index).Bounds));
   function Body_Of (Scan : Scan_Result; Procedure_Effects : Boolean := False) return Body_Scan is
   begin
      return Result : Body_Scan (Scan.State.Scalar_Names.Count) do
         Result.Facts := Initial_Flow (Context_Of (Scan, Procedure_Effects));
         Result.Position := Scan.State.Position;
         Result.Target := Scan.State.Target;
         Result.Capacity := Scan.State.Capacity;
         Result.Assigned := Scan.Assigned;
         Result.Output := Scan.Output;
      end return;
   end Body_Of;
   function Invalid_Body_Model (Scan : Body_Scan) return Body_Scan is
     (Count => Scan.Count,
      Facts => (Count => Scan.Count, Path => Paths.Empty_Context, Values => Scan.Facts.Values),
      Position => 0, Target => 0, Capacity => 0, Assigned => False, Output => False,
      Reads => Scalar_Expressions.No_Reads, Writes => Packages.Empty_State_Set,
      Direct_Uses => Names.No_Operations, Called_Uses => Names.No_Operations, Output_On_Invalid => False)
     with Ghost => Static;
   function Invalid_Body (Scan : Body_Scan) return Body_Scan
     with Global => null,
       Post => (Static =>
         Invalid_Body'Result = Invalid_Body_Model (Scan)
         and then Invalid_Body'Result.Count = Scan.Count
         and then (for all Index in Scan.Facts.Values'Range =>
           Invalid_Body'Result.Facts.Values (Index).Lower =
             Scan.Facts.Values (Index).Lower
           and then Invalid_Body'Result.Facts.Values (Index).Upper =
             Scan.Facts.Values (Index).Upper));
   function Invalid_Body (Scan : Body_Scan) return Body_Scan is
   begin
      return Result : Body_Scan (Scan.Count) do
         Result.Facts := Scan.Facts;
         Result.Facts.Path := Paths.Empty_Context;
         Result.Position := 0;
         Result.Target := 0;
         Result.Capacity := 0;
         Result.Assigned := False;
         Result.Output := False;
         Result.Reads := Scalar_Expressions.No_Reads;
         Result.Writes := Packages.Empty_State_Set;
      end return;
   end Invalid_Body;
   function Completed_Effects (Scan : Body_Scan) return Procedures.Effect_Summary is
     (declare Direct : constant Names.Operation_Set :=
        Names.With_Validity_Query (Scan.Direct_Uses, Scan.Reads.Queries_Validity);
      begin (Direct_Uses => Direct, Transitive_Uses => Names.Union (Direct, Scan.Called_Uses),
             Output_On_Invalid => Scan.Output_On_Invalid, Rejects_Invalid => Paths.Completed (Scan.Facts.Path)))
     with Global => null,
       Post => (Static => Completed_Effects'Result.Output_On_Invalid = Scan.Output_On_Invalid
         and then Completed_Effects'Result.Rejects_Invalid = Paths.Completed (Scan.Facts.Path)
         and then (for all Op in Names.Operation_Kind =>
           Completed_Effects'Result.Direct_Uses (Op) =
             (Scan.Direct_Uses (Op) or (Op = Names.Validity_Call and Scan.Reads.Queries_Validity))
           and then Completed_Effects'Result.Transitive_Uses (Op) =
             (Completed_Effects'Result.Direct_Uses (Op) or Scan.Called_Uses (Op))));

   function Expand_Body
     (Context : Body_Context; Scan : Body_Scan; Original : Parser_State) return Scan_Result is
     (State => (Original with delta Position => Scan.Position,
       Direct_Uses => Names.Union (Original.Direct_Uses, Completed_Effects (Scan).Direct_Uses),
       Names => Context.Names,
       Scalar_Names => Context.Scalar_Names, Boolean_Names => Context.Boolean_Names,
       Dynamic_First => Context.Dynamic_First, Dynamic_After => Context.Dynamic_After,
       Target => Scan.Target, Capacity => Scan.Capacity),
      Assigned => Scan.Assigned, Output => Scan.Output);
   function Valid_Context (Text : String; Context : Body_Context) return Boolean is
     (Context.Context_First <= Text'Last + 1
      and then Valid_Name_State (Text, Context.Package_First, Context.Package_After)
      and then Valid_Names (Text, Context.Names)
      and then Scalar_Expressions.Valid_Environment (Text, Context.Scalar_Names)
      and then Array_Bindings.Valid_Metadata (Text, Context.Array_Names)
      and then Valid_Booleans (Text, Context.Boolean_Names)
      and then Valid_Name_State (Text, Context.Mask_First, Context.Mask_After)
      and then Valid_Declaration_Values (Context.Scalar_Names, Context.Declaration_Count)
      and then Valid_Mutable_Bounds (Context.Scalar_Names)
      and then (for all Index in 1 .. Context.Scalar_Names.Count =>
        (if Context.Scalar_Names.Items (Index).Mutable and then not Context.Elaborating then
           Context.Scalar_Names.Items (Index).Bounds = Context.Scalar_Names.Items (Index).Declared_Bounds))
      and then Valid_Name_State (Text, Context.Dynamic_First, Context.Dynamic_After));
   function Included (Value, Bounds : Scalars.Interval) return Boolean is
     (Scalars.Is_Empty (Value)
      or else (not Scalars.Is_Empty (Bounds) and then Value.Lower >= Bounds.Lower
        and then Value.Upper <= Bounds.Upper));
   function Valid_Flow (Context : Body_Context; Facts : Scalar_Flow) return Boolean is
     (Facts.Count = Context.Scalar_Names.Count
      and then (for all Index in Facts.Values'Range =>
        (if Context.Scalar_Names.Items (Index).Mutable then
           not Scalars.Is_Empty (Facts.Values (Index))
           and then Included (Facts.Values (Index), Context.Scalar_Names.Items (Index).Declared_Bounds)
         elsif Index > Context.Declaration_Count then
           Included (Facts.Values (Index), Context.Scalar_Names.Items (Index).Bounds)
         elsif Context.Scalar_Names.Items (Index).Bounds.Lower < Context.Scalar_Names.Items (Index).Bounds.Upper then
           not Scalars.Is_Empty (Facts.Values (Index))
           and then Included (Facts.Values (Index), Context.Scalar_Names.Items (Index).Bounds)
         else Facts.Values (Index) = Context.Scalar_Names.Items (Index).Bounds)));
   function Valid_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;
   function Valid_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan) return Boolean is
     (Scan.Position <= Text'Last + 1 and then Scan.Target <= Context.Names.Count
      and then Valid_Flow (Context, Scan.Facts));

   function Joined (Left, Right : Scalar_Flow) return Scalar_Flow
     with Ghost => Static, Global => null, Pre => Left.Count = Right.Count,
       Post => Joined'Result.Count = Left.Count
         and then Joined'Result.Path = Paths.Join (Left.Path, Right.Path)
         and then (for all Index in Joined'Result.Values'Range =>
           Joined'Result.Values (Index) = Scalars.Join (Left.Values (Index), Right.Values (Index))
           and then
             (if Scalars.Is_Empty (Left.Values (Index)) then
                (if Scalars.Is_Empty (Right.Values (Index)) then
                   Scalars.Is_Empty (Joined'Result.Values (Index))
                 else Joined'Result.Values (Index) = Right.Values (Index))
              elsif Scalars.Is_Empty (Right.Values (Index)) then
                Joined'Result.Values (Index) = Left.Values (Index)
              else
                not Scalars.Is_Empty (Joined'Result.Values (Index))
                and then Joined'Result.Values (Index).Lower =
                  Scalars.Value'Min (Left.Values (Index).Lower, Right.Values (Index).Lower)
                and then Joined'Result.Values (Index).Upper =
                  Scalars.Value'Max (Left.Values (Index).Upper, Right.Values (Index).Upper))
           and then
             (if not Scalars.Is_Empty (Left.Values (Index))
               and then Left.Values (Index) = Right.Values (Index)
              then Joined'Result.Values (Index) = Left.Values (Index)));
   function Joined (Left, Right : Scalar_Flow) return Scalar_Flow is
      Result : Scalar_Flow (Left.Count) := Left;
   begin
      Result.Path := Paths.Join (Left.Path, Right.Path);
      for Index in Result.Values'Range loop
         pragma Loop_Invariant (Result.Path = Paths.Join (Left.Path, Right.Path));
         pragma Loop_Invariant
           (Static => (for all Done in Result.Values'First .. Index - 1 =>
             Result.Values (Done) = Scalars.Join (Left.Values (Done), Right.Values (Done))));
         Result.Values (Index) := Scalars.Join (Left.Values (Index), Right.Values (Index));
      end loop;
      return Result;
   end Joined;
   procedure Join_Into (Left : in out Scalar_Flow; Right : Scalar_Flow)
     with Global => null, Pre => Left.Count = Right.Count,
       Post => (Static => Left = Joined (Left'Old, Right)
         and then Left.Count = Left'Old.Count
         and then Left.Path = Paths.Join (Left'Old.Path, Right.Path)
         and then (for all Index in Left.Values'Range =>
           Left.Values (Index) = Scalars.Join (Left'Old.Values (Index), Right.Values (Index))));
   procedure Join_Into (Left : in out Scalar_Flow; Right : Scalar_Flow) is
   begin
      Left.Path := Paths.Join (Left.Path, Right.Path);
      for Index in Left.Values'Range loop
         pragma Loop_Invariant
           (Static => (for all Done in Left.Values'First .. Index - 1 =>
             Left.Values (Done) = Scalars.Join (Left'Loop_Entry.Values (Done), Right.Values (Done))));
         pragma Loop_Invariant
           (Static => (for all Pending in Index .. Left.Values'Last =>
             Left.Values (Pending) = Left'Loop_Entry.Values (Pending)));
         Left.Values (Index) := Scalars.Join (Left.Values (Index), Right.Values (Index));
      end loop;
   end Join_Into;
   --  Declaration constants have nonempty bounds.  This is the only extra
   --  premise needed for Join to preserve their exact stored interval.
   procedure Lemma_Joined_Flow
     (Context : Body_Context; Left, Right : Scalar_Flow)
     with Ghost => Static, Global => null,
       Pre => Valid_Declaration_Values (Context.Scalar_Names, Context.Declaration_Count)
         and then Valid_Flow (Context, Left) and then Valid_Flow (Context, Right),
       Post => Valid_Flow (Context, Joined (Left, Right));
   procedure Lemma_Joined_Flow
     (Context : Body_Context; Left, Right : Scalar_Flow) is
      Result : constant Scalar_Flow (Left.Count) := Joined (Left, Right);
   begin
      for Index in Result.Values'Range loop
         if Context.Scalar_Names.Items (Index).Mutable then
            pragma Assert (not Scalars.Is_Empty (Result.Values (Index)));
            pragma Assert
              (Included (Result.Values (Index),
                Context.Scalar_Names.Items (Index).Declared_Bounds));
         elsif Index > Context.Declaration_Count then
            pragma Assert
              (Included (Result.Values (Index), Context.Scalar_Names.Items (Index).Bounds));
         elsif Context.Scalar_Names.Items (Index).Bounds.Lower < Context.Scalar_Names.Items (Index).Bounds.Upper then
            pragma Assert (not Scalars.Is_Empty (Result.Values (Index)));
            pragma Assert (Included (Result.Values (Index), Context.Scalar_Names.Items (Index).Bounds));
         else
            pragma Assert
              (not Scalars.Is_Empty (Context.Scalar_Names.Items (Index).Bounds));
            pragma Assert
              (Result.Values (Index) = Context.Scalar_Names.Items (Index).Bounds);
         end if;
         pragma Loop_Invariant
           (for all Done in Result.Values'First .. Index =>
             (if Context.Scalar_Names.Items (Done).Mutable then
                not Scalars.Is_Empty (Result.Values (Done))
                and then Included (Result.Values (Done),
                  Context.Scalar_Names.Items (Done).Declared_Bounds)
              elsif Done > Context.Declaration_Count then
                Included (Result.Values (Done), Context.Scalar_Names.Items (Done).Bounds)
              elsif Context.Scalar_Names.Items (Done).Bounds.Lower < Context.Scalar_Names.Items (Done).Bounds.Upper then
                not Scalars.Is_Empty (Result.Values (Done))
                and then Included (Result.Values (Done), Context.Scalar_Names.Items (Done).Bounds)
              else Result.Values (Done) = Context.Scalar_Names.Items (Done).Bounds));
      end loop;
   end Lemma_Joined_Flow;
   procedure Widen_Into (Context : Body_Context; Facts : in out Scalar_Flow)
     with Global => null, Pre => Facts.Count = Context.Scalar_Names.Count,
       Post => Facts.Path = Facts'Old.Path
         and then (for all Index in Facts.Values'Range =>
           Facts.Values (Index) =
             (if Context.Scalar_Names.Items (Index).Mutable
              then Context.Scalar_Names.Items (Index).Declared_Bounds else Facts'Old.Values (Index)));
   procedure Widen_Into (Context : Body_Context; Facts : in out Scalar_Flow) is
   begin
      for Index in Facts.Values'Range loop
         pragma Loop_Invariant (Facts.Path = Facts'Loop_Entry.Path);
         pragma Loop_Invariant
           (Static => (for all Done in Facts.Values'First .. Index - 1 =>
             Facts.Values (Done) =
               (if Context.Scalar_Names.Items (Done).Mutable
                then Context.Scalar_Names.Items (Done).Declared_Bounds else Facts'Loop_Entry.Values (Done))));
         pragma Loop_Invariant
           (Static => (for all Pending in Index .. Facts.Values'Last =>
             Facts.Values (Pending) = Facts'Loop_Entry.Values (Pending)));
         if Context.Scalar_Names.Items (Index).Mutable then
            Facts.Values (Index) := Context.Scalar_Names.Items (Index).Declared_Bounds;
         end if;
      end loop;
   end Widen_Into;

   function Reading_Names (Context : Body_Context; Facts : Scalar_Flow)
      return Scalar_Expressions.Environment
     with Ghost => Static, Global => null, Pre => Facts.Count = Context.Scalar_Names.Count,
       Post => Reading_Names'Result.Count = Context.Scalar_Names.Count
         and then (for all Index in Scalar_Expressions.Binding_Index =>
           Reading_Names'Result.Items (Index) =
             (if Index <= Facts.Count
               and then Reads_Flow_Bounds (Context.Scalar_Names.Items (Index), Index, Context.Declaration_Count)
              then (Context.Scalar_Names.Items (Index) with delta Bounds => Facts.Values (Index))
              else Context.Scalar_Names.Items (Index)))
         and then (for all Index in Scalar_Expressions.Binding_Index =>
           Reading_Names'Result.Items (Index) =
             Scalar_Binding_At (Context.Scalar_Names, Facts, Context.Declaration_Count, Index));
   function Reading_Names (Context : Body_Context; Facts : Scalar_Flow)
      return Scalar_Expressions.Environment is
      Result : Scalar_Expressions.Environment := Context.Scalar_Names;
   begin
      for Index in Facts.Values'Range loop
         pragma Loop_Invariant (Result.Count = Context.Scalar_Names.Count);
         pragma Loop_Invariant
           (Static => (for all Cell in Scalar_Expressions.Binding_Index => Result.Items (Cell) =
             (if Cell < Index and then Reads_Flow_Bounds (Context.Scalar_Names.Items (Cell), Cell, Context.Declaration_Count)
              then (Context.Scalar_Names.Items (Cell) with delta Bounds => Facts.Values (Cell))
              else Context.Scalar_Names.Items (Cell))));
         if Reads_Flow_Bounds (Context.Scalar_Names.Items (Index), Index, Context.Declaration_Count) then
            Result.Items (Index).Bounds := Facts.Values (Index);
         end if;
      end loop;
      return Result;
   end Reading_Names;
   function Read_Scalar_In_Flow
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Array_Reads : Scalar_Expressions.Array_Read_Mode := Scalar_Expressions.All_Elements;
      Catalog : Function_Catalog := No_Functions; Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Flow (Context, Facts)
         and then Position <= Text'Last + 1 and then Valid_Name_State (Text, Mask_First, Mask_After),
       Post => (Runtime => Read_Scalar_In_Flow'Result.After = 0
         or else (Read_Scalar_In_Flow'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Scalar_In_Flow'Result.Operands > 0),
         Static => Read_Scalar_In_Flow'Result = Read_Integer_Expression
           (Text, Position, Context.Scalar_Names, Mask_First, Mask_After, Arrays => Context.Array_Names,
            Initials => Initials, Elaborating => Context.Elaborating, Array_Reads => Array_Reads, Facts => Facts,
            Declaration_Count => Context.Declaration_Count,
            Exec_Context => Context, Catalog => Catalog, Watch => Watch)
           and then Valid_Result_Reads (Catalog, Watch, Read_Scalar_In_Flow'Result.After, Read_Scalar_In_Flow'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 21);
   pragma No_Inline (Read_Scalar_In_Flow);
   function Read_Scalar_In_Flow
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Array_Reads : Scalar_Expressions.Array_Read_Mode := Scalar_Expressions.All_Elements;
      Catalog : Function_Catalog := No_Functions; Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
      Overlay : constant Scalar_Expressions.Environment := Reading_Names (Context, Facts) with Ghost => Static;
   begin
      pragma Assert (Static => (for all Index in Scalar_Expressions.Binding_Index =>
        Overlay.Items (Index) = Scalar_Binding_At (Context.Scalar_Names, Facts, Context.Declaration_Count, Index)));
      return Read_Integer_Expression (Text, Position, Context.Scalar_Names, Mask_First, Mask_After, Arrays => Context.Array_Names,
            Initials => Initials, Elaborating => Context.Elaborating, Array_Reads => Array_Reads, Facts => Facts,
            Declaration_Count => Context.Declaration_Count,
            Exec_Context => Context, Catalog => Catalog, Watch => Watch);
   end Read_Scalar_In_Flow;
   --  Counted bounds must not expose constant-component folding to the pinned
   --  frontend. Carry the restricted mode through the same checked reading.
   function Read_Counted_Bound
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Mask_First : Literal_Position; Mask_After : Literal_Position;
      Catalog : Function_Catalog := No_Functions; Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Flow (Context, Facts)
         and then Position <= Text'Last + 1 and then Valid_Name_State (Text, Mask_First, Mask_After),
       Post => (Runtime => Read_Counted_Bound'Result.After = 0
         or else (Read_Counted_Bound'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Counted_Bound'Result.Operands > 0),
         Static => Read_Counted_Bound'Result = Read_Scalar_In_Flow
           (Text, Context, Position, Facts, Mask_First, Mask_After,
            Array_Reads => Scalar_Expressions.Mutable_Elements,
            Catalog => Catalog, Watch => Watch)
           and then Valid_Result_Reads (Catalog, Watch,
             Read_Counted_Bound'Result.After, Read_Counted_Bound'Result.Reads));
   pragma No_Inline (Read_Counted_Bound);
   function Read_Counted_Bound
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Mask_First : Literal_Position; Mask_After : Literal_Position;
      Catalog : Function_Catalog := No_Functions; Watch : Watched_Object := No_Watched_Object)
      return Scalar_Expressions.Expression_Result is
     (Read_Scalar_In_Flow (Text, Context, Position, Facts, Mask_First, Mask_After,
       Array_Reads => Scalar_Expressions.Mutable_Elements,
            Catalog => Catalog, Watch => Watch));
   function Read_String_In_Flow
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Expression_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Flow (Context, Facts)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Position <= Text'Last + 1,
       Post => (Runtime => Read_String_In_Flow'Result.After = 0
         or else Read_String_In_Flow'Result.After in Position + 1 .. Text'Last + 1,
         Static => Read_String_In_Flow'Result = Expression_At
           (Text, Position, Context.Names, Context.Scalar_Names,
            Integer_Hidden => Context.Integer_Hidden or else Boolean_Hides_Integer (Text, Context.Boolean_Names)
              or else (Context.Mask_First /= 0 and then
                Name_Is (Text, Context.Mask_First, Context.Mask_After, Integer_Type_Word)), Arrays => Context.Array_Names,
            Initials => Initials, Elaborating => Context.Elaborating, Context_First => Context.Context_First,
            Facts => Facts, Declaration_Count => Context.Declaration_Count,
            Exec_Context => Context, Catalog => Catalog, Policy => Policy)
           and then Valid_Result_Reads (Catalog, Policy.Watch, Read_String_In_Flow'Result.After, Read_String_In_Flow'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 28);
   pragma No_Inline (Read_String_In_Flow);
   function Read_String_In_Flow
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Expression_Result is
   begin
      return Expression_At (Text, Position, Context.Names, Context.Scalar_Names,
         Integer_Hidden => Context.Integer_Hidden or else Boolean_Hides_Integer (Text, Context.Boolean_Names)
           or else (Context.Mask_First /= 0 and then
             Name_Is (Text, Context.Mask_First, Context.Mask_After, Integer_Type_Word)), Arrays => Context.Array_Names,
            Initials => Initials, Elaborating => Context.Elaborating, Context_First => Context.Context_First,
            Facts => Facts, Declaration_Count => Context.Declaration_Count,
            Exec_Context => Context, Catalog => Catalog, Policy => Policy);
   end Read_String_In_Flow;

   function Body_Token_Model
     (Text : String; Context : Body_Context; Scan : Body_Scan; Token : Token_Kind)
      return Body_Scan is
     (Scan with delta Position => Take_Token (Text, Scan.Position, Token))
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan);
   function Body_Token
     (Text : String; Context : Body_Context; Scan : Body_Scan; Token : Token_Kind)
      return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => (Runtime => Valid_Body (Text, Context, Body_Token'Result)
         and then (Body_Token'Result.Position = 0
           or else Body_Token'Result.Position > Scan.Position),
         Static => Body_Token'Result = Body_Token_Model (Text, Context, Scan, Token));
   function Body_Token
     (Text : String; Context : Body_Context; Scan : Body_Scan; Token : Token_Kind)
      return Body_Scan is
   begin
      return Result : Body_Scan (Scan.Count) do
         Result := Scan;
         Result.Position := Take_Token (Text, Scan.Position, Token);
      end return;
   end Body_Token;

   function Summary_Of (Value : Expression_Result) return Length_Intervals.Summary is
     (Value.Minimum_Length, Value.Static_Length, Value.Dynamic_Count, Value.Empty_Value);
   function Bound_Of (Value : Binding_Info) return Paths.Bound is
     (Value.Static_Length, Value.Dynamic);
   function Binding_Summary (Value : Binding_Info) return Length_Intervals.Summary is
     ((if Value.Dynamic then 0 else Value.Static_Length),
      (if Value.Dynamic then 0 else Value.Static_Length), (if Value.Dynamic then 1 else 0), False);

   type Comparison_Result is record
      After : Literal_Position;
      Operator : Paths.Comparison;
   end record;
   function Scalar_Comparison_At (Text : String; Position : Literal_Position)
      return Comparison_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => Scalar_Comparison_At'Result.After = 0
         or else Scalar_Comparison_At'Result.After in Position + 1 .. Text'Last + 1;
   function Scalar_Comparison_At (Text : String; Position : Literal_Position)
      return Comparison_Result is
     (if Take_Token (Text, Position, Not_Equal) /= 0 then
        (Take_Token (Text, Position, Not_Equal), Paths.Unequal)
      elsif Take_Token (Text, Position, Less_Equal) /= 0 then
        (Take_Token (Text, Position, Less_Equal), Paths.Less_Equal)
      elsif Take_Token (Text, Position, Greater_Equal) /= 0 then
        (Take_Token (Text, Position, Greater_Equal), Paths.Greater_Equal)
      elsif Take_Token (Text, Position, Equal) /= 0 then
        (Take_Token (Text, Position, Equal), Paths.Equal)
      elsif Take_Token (Text, Position, Less) /= 0 then
        (Take_Token (Text, Position, Less), Paths.Less)
      elsif Take_Token (Text, Position, Greater) /= 0 then
        (Take_Token (Text, Position, Greater), Paths.Greater)
      else (0, Paths.Equal));

   type Length_Result is record
      After : Literal_Position;
      Value : Paths.Bound;
   end record;
   function Length_At
     (Text : String; Context : Body_Context; Position : Literal_Position; Literal : Boolean)
      return Length_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context),
       Post => Length_At'Result.After = 0
         or else Length_At'Result.After in Position + 1 .. Text'Last + 1;
   function Length_At
     (Text : String; Context : Body_Context; Position : Literal_Position; Literal : Boolean)
      return Length_Result is
     (declare
        First : constant Literal_Position := Skip_At (Text, Position);
        After : constant Literal_Position := Name_After (Text, First);
        Index : constant Binding_Count := Lookup_Name (Text, Context.Names, First, After);
        Number : constant Silver_Integer_Literals.Literal_Result :=
          Silver_Integer_Literals.Read_Integer (Text, First);
      begin
        (if Literal and then Number.After /= 0 then (Number.After, (Number.Value, False))
         elsif Index = 0 or else Context.Names.Items (Index).Is_Character
           or else Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After) /= 0
         then (0, (0, False))
         else (Take_Token (Text, Take_Token (Text, After, Apostrophe), Length_Name),
           Bound_Of (Context.Names.Items (Index)))));

   type Condition_Result (Count : Scalar_Expressions.Binding_Count) is record
      After : Literal_Position;
      When_True, When_False : Scalar_Flow (Count);
      Reads : Scalar_Expressions.Read_Effect;
   end record;
   function Invalid_Condition (Facts : Scalar_Flow) return Condition_Result is
     (Count => Facts.Count, After => 0, Reads => Scalar_Expressions.No_Reads,
      When_True => (Facts with delta Path => Paths.Empty_Context),
      When_False => (Facts with delta Path => Paths.Empty_Context))
     with Ghost => Static;
   function Valid_Condition (Context : Body_Context; Result : Condition_Result) return Boolean is
     (Valid_Flow (Context, Result.When_True) and then Valid_Flow (Context, Result.When_False));
   --  A Character relation requires a typed name or indexed component. Two
   --  unqualified character literals alone are ambiguous among Ada's three
   --  predefined character types. Byte comparisons retain no scalar facts.
   function Character_Condition
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After) and then Valid_Flow (Context, Facts)
         and then Position <= Text'Last + 1,
       Post => (Runtime => Valid_Condition (Context, Character_Condition'Result)
         and then (Character_Condition'Result.After = 0
           or else Character_Condition'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Character_Condition'Result.After, Character_Condition'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 24);
   function Character_Condition
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result is
     (declare
        Left : constant Value_Result := Character_At
          (Text, Position, Context.Names, Context.Scalar_Names, Context.Array_Names, Initials, Context.Elaborating,
             Facts, Context.Declaration_Count,
             Exec_Context => Context, Catalog => Catalog, Policy => Policy);
        Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After);
        Right : constant Value_Result :=
          (if Operator.After = 0 then Invalid_Value else Character_At
             (Text, Operator.After, Context.Names, Context.Scalar_Names, Context.Array_Names, Initials, Context.Elaborating,
             Facts, Context.Declaration_Count,
             Exec_Context => Context, Catalog => Catalog, Policy => Policy));
      begin
        (if Left.After = 0 or else Operator.After = 0 or else Right.After <= Position
           or else not (Left.Nonliteral_Seen or else Right.Nonliteral_Seen)
         then (Count => Facts.Count, After => 0, Reads => Scalar_Expressions.No_Reads,
           When_True => (Facts with delta Path => Paths.Empty_Context),
           When_False => (Facts with delta Path => Paths.Empty_Context))
         else (Count => Facts.Count, After => Right.After, Reads => Scalar_Expressions.Union_Reads (Left.Reads, Right.Reads), When_True => Facts, When_False => Facts)));

   procedure Invalidate_Condition (Facts : Scalar_Flow; Result : out Condition_Result)
     with Global => null, Pre => Result.Count = Facts.Count,
       Post => (Static => Result = Invalid_Condition (Facts));
   procedure Invalidate_Condition (Facts : Scalar_Flow; Result : out Condition_Result) is
   begin
      Result.After := 0;
      Result.Reads := Scalar_Expressions.No_Reads;
      Result.When_True := Facts;
      Result.When_False := Facts;
      Result.When_True.Path := Paths.Empty_Context;
      Result.When_False.Path := Paths.Empty_Context;
   end Invalidate_Condition;
   --  Each visible body separately proves its Logical_Equal annotation.
   --  Array extensionality is isolated from the enclosing record layers.
   function Same_Interval (Left, Right : Scalars.Interval) return Boolean is
     (Left.Lower = Right.Lower and then Left.Upper = Right.Upper)
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Path (Left, Right : Paths.Context) return Boolean is
     (Left.Lower = Right.Lower and then Left.Upper = Right.Upper
      and then Left.Valid_Reachable = Right.Valid_Reachable
      and then Left.Invalid_Reachable = Right.Invalid_Reachable
      and then Left.Invalid_Rejected = Right.Invalid_Rejected)
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Values (Left, Right : Interval_Vector) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last
      and then (for all Index in Left'Range =>
        Same_Interval (Left (Index), Right (Index))))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Flow (Left, Right : Scalar_Flow) return Boolean is
     (Left.Count = Right.Count and then Same_Path (Left.Path, Right.Path)
      and then Same_Values (Left.Values, Right.Values))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_State_Set (Left, Right : Packages.State_Set) return Boolean is
     (for all Index in Packages.State_Index => Left (Index) = Right (Index))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Read_Effect (Left, Right : Scalar_Expressions.Read_Effect) return Boolean is
     (Left.Watched_Object = Right.Watched_Object and then Left.Queries_Validity = Right.Queries_Validity
      and then (for all I in Packages.Routine_Index => Left.Direct_Callees (I) = Right.Direct_Callees (I))
      and then Same_State_Set (Left.State_Reads, Right.State_Reads))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Body (Left, Right : Body_Scan) return Boolean is
     (Left.Count = Right.Count and then Same_Flow (Left.Facts, Right.Facts)
      and then Left.Position = Right.Position and then Left.Target = Right.Target
      and then Left.Capacity = Right.Capacity
      and then Left.Assigned = Right.Assigned and then Left.Output = Right.Output
      and then Left.Direct_Uses = Right.Direct_Uses and then Left.Called_Uses = Right.Called_Uses
      and then Left.Output_On_Invalid = Right.Output_On_Invalid
      and then Same_Read_Effect (Left.Reads, Right.Reads)
      and then Same_State_Set (Left.Writes, Right.Writes))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);
   function Same_Condition (Left, Right : Condition_Result) return Boolean is
     (Left.Count = Right.Count and then Left.After = Right.After
      and then Same_Read_Effect (Left.Reads, Right.Reads)
      and then Same_Flow (Left.When_True, Right.When_True)
      and then Same_Flow (Left.When_False, Right.When_False))
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);

   procedure Lemma_Condition_Equality (Left, Right : Condition_Result)
     with Ghost => Static, Global => null,
       Pre => Left = Right,
       Post => Same_Condition (Left, Right)
   is
   begin
      --  Ada record equality exposes the discriminant and scalar components.
      pragma Assert (Static => Left.Count = Right.Count);
      pragma Assert (Static => Left.After = Right.After);
      pragma Assert (Static => Left.Reads = Right.Reads);
      pragma Assert (Static => Same_State_Set (Left.Reads.State_Reads, Right.Reads.State_Reads));
      pragma Assert (Static => Same_Read_Effect (Left.Reads, Right.Reads));
      pragma Assert (Static => Left.When_True.Count = Left.Count);
      pragma Assert (Static => Left.When_False.Count = Left.Count);
      pragma Assert (Static => Right.When_True.Count = Right.Count);
      pragma Assert (Static => Right.When_False.Count = Right.Count);
      pragma Assert (Static => Left.When_True.Path = Right.When_True.Path);
      pragma Assert (Static => Left.When_False.Path = Right.When_False.Path);
      pragma Assert (Static => Same_Path (Left.When_True.Path, Right.When_True.Path));
      pragma Assert (Static => Same_Path (Left.When_False.Path, Right.When_False.Path));

      --  Predefined array equality alone permits sliding. These component
      --  constraints fix the bounds, including the null range when Count = 0.
      pragma Assert (Static => Left.When_True.Values'First = 1
        and then Left.When_True.Values'Last = Left.Count);
      pragma Assert (Static => Right.When_True.Values'First = 1
        and then Right.When_True.Values'Last = Right.Count);
      pragma Assert (Static => Left.When_False.Values'First = 1
        and then Left.When_False.Values'Last = Left.Count);
      pragma Assert (Static => Right.When_False.Values'First = 1
        and then Right.When_False.Values'Last = Right.Count);
      pragma Assert (Static => Left.When_True.Values = Right.When_True.Values);
      pragma Assert (Static => Left.When_False.Values = Right.When_False.Values);
      pragma Assert (Static =>
        (for all Index in Left.When_True.Values'Range =>
           Left.When_True.Values (Index).Lower = Right.When_True.Values (Index).Lower
           and then Left.When_True.Values (Index).Upper = Right.When_True.Values (Index).Upper));
      pragma Assert (Static =>
        (for all Index in Left.When_False.Values'Range =>
           Left.When_False.Values (Index).Lower = Right.When_False.Values (Index).Lower
           and then Left.When_False.Values (Index).Upper = Right.When_False.Values (Index).Upper));
      pragma Assert (Static =>
        (for all Index in Left.When_True.Values'Range =>
           Same_Interval (Left.When_True.Values (Index), Right.When_True.Values (Index))));
      pragma Assert (Static =>
        (for all Index in Left.When_False.Values'Range =>
           Same_Interval (Left.When_False.Values (Index), Right.When_False.Values (Index))));
      pragma Assert (Static => Same_Values (Left.When_True.Values, Right.When_True.Values));
      pragma Assert (Static => Same_Values (Left.When_False.Values, Right.When_False.Values));
      pragma Assert (Static => Same_Flow (Left.When_True, Right.When_True));
      pragma Assert (Static => Same_Flow (Left.When_False, Right.When_False));
      pragma Assert (Static => Same_Condition (Left, Right));
   end Lemma_Condition_Equality;

   procedure Lemma_Flow_Equality (Left, Right : Scalar_Flow)
     with Ghost => Static, Global => null,
       Pre => Left = Right,
       Post => Same_Flow (Left, Right)
   is
   begin
      --  Embed equal flows in equal conditions and use the checked bridge.
      pragma Assert (Static => Left.Count = Right.Count);
      Lemma_Condition_Equality
        ((Count => Left.Count, After => 0, When_True => Left, When_False => Left, Reads => Scalar_Expressions.No_Reads),
         (Count => Right.Count, After => 0, When_True => Right, When_False => Right, Reads => Scalar_Expressions.No_Reads));
      pragma Assert (Static => Same_Flow (Left, Right));
   end Lemma_Flow_Equality;

   procedure Lemma_Body_Equality (Left, Right : Body_Scan)
     with Ghost => Static, Global => null,
       Pre => Left = Right,
       Post => Same_Body (Left, Right) and then Left = Right
   is
   begin
      Lemma_Flow_Equality (Left.Facts, Right.Facts);
      pragma Assert (Static => Left.Reads = Right.Reads);
      pragma Assert (Static => Same_State_Set (Left.Reads.State_Reads, Right.Reads.State_Reads));
      pragma Assert (Static => Same_Read_Effect (Left.Reads, Right.Reads));
      pragma Assert (Static => Same_State_Set (Left.Writes, Right.Writes));
   end Lemma_Body_Equality;
   procedure Lemma_Join_Identity (Result, Before, Right : Scalar_Flow)
     with Ghost => Static, Global => null,
       Pre => Result.Count = Before.Count and then Before.Count = Right.Count
         and then Result.Path = Paths.Join (Before.Path, Right.Path)
         and then (for all Index in Result.Values'Range =>
           Result.Values (Index) = Scalars.Join (Before.Values (Index), Right.Values (Index))),
       Post => Same_Flow (Result, Joined (Before, Right))
         and then Result = Joined (Before, Right)
   is
      Model : constant Scalar_Flow (Before.Count) := Joined (Before, Right);
   begin
      Lemma_Flow_Equality (Model, Joined (Before, Right));
      pragma Assert (Static => Same_Path (Result.Path, Model.Path));
      pragma Assert (Static =>
        (for all Index in Result.Values'Range =>
          Same_Interval (Result.Values (Index), Model.Values (Index))));
      pragma Assert (Static => Same_Values (Result.Values, Model.Values));
      pragma Assert (Static => Same_Flow (Result, Model));
   end Lemma_Join_Identity;

   function Scalar_Operator (Operator : Paths.Comparison) return Scalars.Comparison is
     (case Operator is
        when Paths.Equal => Scalars.Equal, when Paths.Unequal => Scalars.Unequal,
        when Paths.Less => Scalars.Less, when Paths.Less_Equal => Scalars.Less_Equal,
        when Paths.Greater => Scalars.Greater, when Paths.Greater_Equal => Scalars.Greater_Equal);
   function Refine_Or_Keep
     (Bounds : Scalars.Interval; Operator : Scalars.Comparison; Threshold : Scalars.Value; Truth : Boolean)
      return Scalars.Interval is
     (declare Refined : constant Scalars.Interval := Scalars.Refine (Bounds, Operator, Threshold, Truth);
      begin (if Scalars.Is_Empty (Refined) then Bounds else Refined))
     with Post => (Static => Included (Refine_Or_Keep'Result, Bounds)
       and then (Scalars.Is_Empty (Refine_Or_Keep'Result) = Scalars.Is_Empty (Bounds)));
   function Bare_Target
     (Text : String; Context : Body_Context; Position, After : Literal_Position)
      return Scalar_Expressions.Binding_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Position <= Text'Last + 1
         and then After <= Text'Last + 1,
       Post => Bare_Target'Result <= Context.Scalar_Names.Count
         and then (Bare_Target'Result = 0
           or else Reads_Flow_Bounds (Context.Scalar_Names.Items (Bare_Target'Result),
             Bare_Target'Result, Context.Declaration_Count));
   function Bare_Target
     (Text : String; Context : Body_Context; Position, After : Literal_Position)
      return Scalar_Expressions.Binding_Count is
     (declare Reference : constant Scalar_Expressions.Name_Reference :=
        Scalar_Expressions.Read_Reference (Text, Position);
      Last : constant Literal_Position := Reference.After;
      Index : constant Scalar_Expressions.Binding_Count :=
        Scalar_Expressions.Lookup (Text, Context.Scalar_Names, Reference.First, Last,
          Reference.Qualifier_First, Reference.Qualifier_After);
      begin
        (if Index /= 0 and then Last = After
          and then Reads_Flow_Bounds (Context.Scalar_Names.Items (Index), Index, Context.Declaration_Count)
         then Index else 0));
   function Refined_Flow
     (Facts : Scalar_Flow; Index : Scalar_Expressions.Binding_Count;
      Operator : Scalars.Comparison; Threshold : Scalars.Value; Truth : Boolean)
      return Scalar_Flow is
     (if Index = 0 then Facts else
       (Facts with delta Values => (Facts.Values with delta Index =>
         Refine_Or_Keep (Facts.Values (Index), Operator, Threshold, Truth))))
     with Ghost => Static, Pre => Index <= Facts.Count;
   procedure Refine_Slot_Into
     (Flow : in out Scalar_Flow; Index : Scalar_Expressions.Binding_Index;
      Operator : Scalars.Comparison; Threshold : Scalars.Value; Truth : Boolean)
     with Global => null, Pre => Index <= Flow.Count,
       Post => (Static => Flow = Refined_Flow (Flow'Old, Index, Operator, Threshold, Truth)
         and then Same_Flow (Flow, Refined_Flow (Flow'Old, Index, Operator, Threshold, Truth)));
   procedure Refine_Slot_Into
     (Flow : in out Scalar_Flow; Index : Scalar_Expressions.Binding_Index;
      Operator : Scalars.Comparison; Threshold : Scalars.Value; Truth : Boolean) is
      Before : constant Scalar_Flow := Flow with Ghost => Static;
   begin
      Flow.Values (Index) := Refine_Or_Keep (Flow.Values (Index), Operator, Threshold, Truth);
      Lemma_Flow_Equality (Flow, Refined_Flow (Before, Index, Operator, Threshold, Truth));
   end Refine_Slot_Into;
   function Scalar_Condition
     (Text : String; Context : Body_Context; Position, Right_Position : Literal_Position;
      Facts : Scalar_Flow; Left, Right : Scalar_Expressions.Expression_Result;
      Operator : Paths.Comparison) return Condition_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Flow (Context, Facts)
         and then Position <= Text'Last + 1 and then Right_Position <= Text'Last + 1
         and then Left.After <= Text'Last + 1 and then Right.After <= Text'Last + 1;
   function Scalar_Condition
     (Text : String; Context : Body_Context; Position, Right_Position : Literal_Position;
      Facts : Scalar_Flow; Left, Right : Scalar_Expressions.Expression_Result;
      Operator : Paths.Comparison) return Condition_Result is
     (declare
        Left_Target : constant Scalar_Expressions.Binding_Count := Bare_Target (Text, Context, Position, Left.After);
        Right_Target : constant Scalar_Expressions.Binding_Count := Bare_Target (Text, Context, Right_Position, Right.After);
        Target : constant Scalar_Expressions.Binding_Count :=
          (if Left_Target /= 0 and then Right.Static and then Right.Bounds.Lower = Right.Bounds.Upper
           then Left_Target
           elsif Right_Target /= 0 and then Left.Static and then Left.Bounds.Lower = Left.Bounds.Upper
           then Right_Target else 0);
        Selected : constant Scalars.Comparison :=
          (if Left_Target /= 0 and then Right.Static and then Right.Bounds.Lower = Right.Bounds.Upper
           then Scalar_Operator (Operator) else Scalars.Swap (Scalar_Operator (Operator)));
        Threshold : constant Scalars.Value :=
          (if Left_Target /= 0 and then Right.Static and then Right.Bounds.Lower = Right.Bounds.Upper
           then Right.Bounds.Lower else Left.Bounds.Lower);
      begin
        (Count => Facts.Count, After => Right.After, Reads => Scalar_Expressions.Union_Reads (Left.Reads, Right.Reads),
         When_True => Refined_Flow (Facts, Target, Selected, Threshold, True),
         When_False => Refined_Flow (Facts, Target, Selected, Threshold, False)));
   function Boolean_Component
     (Text : String; Context : Body_Context; Position : Literal_Position; Name : Scalar_Expressions.Name_Reference;
      Target : Array_Bindings.Binding_Index; Facts : Scalar_Flow; Catalog : Function_Catalog;
      Policy : Input_Policy; Initials : Array_Bindings.Element_Array) return Input_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)
         and then Target <= Context.Array_Names.Count and then Name.Qualifier_First = 0
         and then Name.First > 0 and then Valid_Name_State (Text, Name.First, Name.After)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After),
       Post => (Runtime => (if Boolean_Component'Result.After = 0 then Boolean_Component'Result = Invalid_Input
         else Boolean_Component'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Boolean_Component'Result.After, Boolean_Component'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 13);
   function Boolean_Component
     (Text : String; Context : Body_Context; Position : Literal_Position; Name : Scalar_Expressions.Name_Reference;
      Target : Array_Bindings.Binding_Index; Facts : Scalar_Flow; Catalog : Function_Catalog;
      Policy : Input_Policy; Initials : Array_Bindings.Element_Array) return Input_Result is
      Start : constant Literal_Position := Take_Token (Text, Name.After, Left_Parenthesis);
   begin
      if Start <= Position or else not Context.Array_Names.Items (Target).Boolean_Elements
        or else Packages.Same_Name (Text, (Name.First, Name.After), Policy.Mask)
        or else Packages.Same_Name (Text, (Name.First, Name.After), (Context.Mask_First, Context.Mask_After))
        or else Scalar_Expressions.Lookup (Text, Context.Scalar_Names, Name.First, Name.After) /= 0
        or else Policy.Array_Reads = Scalar_Expressions.No_Elements
        or else (Policy.Array_Reads = Scalar_Expressions.Mutable_Elements
          and then not Context.Array_Names.Items (Target).Mutable)
      then return Invalid_Input; end if;
      declare
         Subscript : constant Scalar_Expressions.Expression_Result := Read_Integer_Expression
           (Text, Start, Context.Scalar_Names, Policy.Mask.First, Policy.Mask.After,
            Arrays => Context.Array_Names, Initials => Initials, Elaborating => Context.Elaborating,
            Array_Reads => Scalar_Expressions.No_Elements, Facts => Facts,
            Declaration_Count => Context.Declaration_Count, Exec_Context => Context,
            Catalog => Catalog, Watch => Policy.Watch);
         Close : constant Literal_Position := Take_Token (Text, Subscript.After, Right_Parenthesis);
      begin
         return (if Close <= Position or else Subscript.Operands = Scalar_Expressions.Max_Operands
           or else not Array_Bindings.Contains (Context.Array_Names.Items (Target), Subscript.Bounds)
           then Invalid_Input else (Close, Subscript.Reads));
      end;
   end Boolean_Component;

   function Boolean_Target_Component
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog) return Input_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog),
       Post => (Runtime => (if Boolean_Target_Component'Result.After = 0 then
           Boolean_Target_Component'Result = Invalid_Input
         else Boolean_Target_Component'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, No_Watched_Object,
           Boolean_Target_Component'Result.After, Boolean_Target_Component'Result.Reads));
   function Boolean_Target_Component
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog) return Input_Result is
     (declare
        Name : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, Position);
        Target : constant Array_Bindings.Binding_Count :=
          Array_Bindings.Lookup (Text, Context.Array_Names, Name.First, Name.After);
      begin (if Name.After = 0 or else Name.Qualifier_First /= 0 or else Target = 0 then Invalid_Input else
        Boolean_Component (Text, Context, Position, Name, Target, Facts, Catalog, Ordinary_Input,
          Array_Bindings.Empty_Values)));

   function Boolean_Atom_After
     (Text : String; Context : Body_Context; Position : Literal_Position)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context),
       Post => Boolean_Atom_After'Result = 0
         or else Boolean_Atom_After'Result in Position + 1 .. Text'Last + 1;
   function Boolean_Atom_After
     (Text : String; Context : Body_Context; Position : Literal_Position)
      return Literal_Position is
     (declare Reference : constant Scalar_Expressions.Name_Reference :=
                Scalar_Expressions.Read_Reference (Text, Position);
              First : constant Literal_Position := Reference.First;
              After : constant Literal_Position := Reference.After;
      begin
        (if First = 0 or else After <= First then 0
         elsif Reference.Qualifier_First /= 0 then
           (if Lookup_Boolean (Text, Context.Boolean_Names, First, After,
                 Reference.Qualifier_First, Reference.Qualifier_After) /= 0
            then After else 0)
         elsif (Context.Mask_First /= 0 and then Equal_Name
             (Text, Context.Mask_First, Context.Mask_After, First, After))
           or else Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After) /= 0
           or else Lookup_Name (Text, Context.Names, First, After) /= 0
           or else Array_Bindings.Lookup (Text, Context.Array_Names, First, After) /= 0
           or else Array_Bindings.Lookup_Type (Text, Context.Array_Names.Types, First, After) /= 0
         then 0
         elsif Lookup_Boolean (Text, Context.Boolean_Names, First, After) /= 0 then After
         elsif (Name_Is (Text, First, After, "true") and then not Context.True_Hidden)
           or else (Name_Is (Text, First, After, "false") and then not Context.False_Hidden)
         then After else 0));

   --  A single typed primary selects a name, array component or earlier
   --  function before descending into a payload. Validity calls and grouped
   --  conditions use their existing flow refinements outside this leaf.
   function Read_Boolean_Leaf
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Policy : Input_Policy; Initials : Array_Bindings.Element_Array)
      return Input_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After),
       Post => (Runtime => (if Read_Boolean_Leaf'Result.After = 0 then Read_Boolean_Leaf'Result = Invalid_Input
         else Read_Boolean_Leaf'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Read_Boolean_Leaf'Result.After, Read_Boolean_Leaf'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 14);
   function Read_Boolean_Leaf
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Policy : Input_Policy; Initials : Array_Bindings.Element_Array)
      return Input_Result is
      Name : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, Position);
      Head : constant Packages.Name_Span :=
        (if Name.Qualifier_First = 0 then (Name.First, Name.After)
         else (Name.Qualifier_First, Name.Qualifier_After));
      Flag : Boolean_Count;
      Target : Array_Bindings.Binding_Count;
   begin
      if Name.After = 0 or else Packages.Same_Name (Text, Head, Policy.Mask)
        or else Packages.Same_Name (Text, Head, (Context.Mask_First, Context.Mask_After))
      then return Invalid_Input; end if;
      if Boolean_Atom_After (Text, Context, Position) /= 0 then
         Flag := Lookup_Boolean (Text, Context.Boolean_Names, Name.First, Name.After,
           Name.Qualifier_First, Name.Qualifier_After);
         if Flag = 0 then return (Name.After, Scalar_Expressions.No_Reads); end if;
         return (Name.After, Binding_Read (Catalog, Policy.Watch,
           (Context.Boolean_Names.Items (Flag).First, Context.Boolean_Names.Items (Flag).After),
           Functions.Boolean_Kind, Name.Qualifier_First /= 0));
      elsif Name.Qualifier_First = 0 then
         Target := Array_Bindings.Lookup (Text, Context.Array_Names, Name.First, Name.After);
         if Target /= 0 then
            return Boolean_Component (Text, Context, Position, Name, Target, Facts, Catalog, Policy, Initials);
         end if;
      end if;
      if Catalog.Role = No_User_Calls then return Invalid_Input; end if;
      declare
         Value : constant Scalar_Expressions.Expression_Result := Read_User_Call
           (Text, Context, Position, Facts, Catalog, Functions.Boolean_Kind, Policy, Initials);
      begin
         return (if Value.After = 0 then Invalid_Input else (Value.After, Value.Reads));
      end;
   end Read_Boolean_Leaf;

   type Relation_Operand is (Integer_Operand, Boolean_Operand, String_Operand, Character_Operand);

   --  A Boolean operator inside the leading grouping chain determines the
   --  group independently of its first operand. Otherwise the first primary
   --  determines which typed reader owns its payload, including on failure.
   function Relation_Operand_At
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Relation_Operand
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After);
   function Relation_Operand_At
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Relation_Operand is
      Open_After : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis);
      First : Literal_Position := Skip_At (Text, Position);
      Reference : Scalar_Expressions.Name_Reference;
      Target : Binding_Count;
      Array_Id : Array_Bindings.Binding_Count;
      Start : Literal_Position;
   begin
      if Open_After /= 0 then
         if Group_Contains (Text, Open_After, Boolean_Operator) then return Boolean_Operand; end if;
         First := Skip_At (Text, Scalar_Expressions.Read_Openings (Text, Open_After).Position);
      end if;
      if First = 0 or else First > Text'Last then return Boolean_Operand;
      elsif Text (First) in '0' .. '9' | '+' | '-' then return Integer_Operand;
      elsif Text (First) = Character'Val (34) then return String_Operand;
      elsif Text (First) = Character'Val (39) then return Character_Operand;
      end if;
      if Take_Token (Text, First, Not_Keyword) /= 0 then return Boolean_Operand; end if;
      Reference := Scalar_Expressions.Read_Reference (Text, First);
      if Reference.After = 0 then return Boolean_Operand; end if;
      if Scalar_Expressions.Lookup (Text, Context.Scalar_Names, Reference.First, Reference.After,
        Reference.Qualifier_First, Reference.Qualifier_After) /= 0
      then return Integer_Operand; end if;
      if Catalog.Role /= No_User_Calls then
         declare Head : constant Function_Head := Resolve_Function (Text, Context, Catalog, First, Policy.Mask);
         begin
            if Head.Origin /= No_Function then
               return (if Function_Signature (Catalog, Head).Result_Kind = Functions.Integer_Kind
                 then Integer_Operand else Boolean_Operand);
            end if;
         end;
      end if;
      if Reference.Qualifier_First /= 0 then return Boolean_Operand;
      elsif Name_Is (Text, Reference.First, Reference.After, "abs") then return Integer_Operand;
      end if;
      Array_Id := Array_Bindings.Lookup (Text, Context.Array_Names, Reference.First, Reference.After);
      if Array_Id /= 0 then
         if Context.Array_Names.Items (Array_Id).Boolean_Elements then return Boolean_Operand;
         else return Integer_Operand; end if;
      elsif Array_Bindings.Lookup_Type (Text, Context.Array_Names.Types, Reference.First, Reference.After) /= 0 then
         return Integer_Operand;
      end if;
      Target := Lookup_Name (Text, Context.Names, Reference.First, Reference.After);
      if Target /= 0 then
         if Context.Names.Items (Target).Is_Character then return Character_Operand; end if;
         Start := Take_Token (Text, Reference.After, Left_Parenthesis);
         if Start /= 0 and then not Group_Contains (Text, Start, Index_Range) then
            return Character_Operand;
         else return String_Operand; end if;
      elsif Boolean_Atom_After (Text, Context, First) /= 0 then return Boolean_Operand;
      elsif Name_Is (Text, Reference.First, Reference.After, Integer_Type_Word)
        and then Take_Token (Text, Reference.After, Apostrophe) /= 0
      then return String_Operand;
      else return Boolean_Operand;
      end if;
   end Relation_Operand_At;

   function Condition_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts),
       Post => (Runtime => Condition_Model'Result.Count = Facts.Count
         and then Valid_Condition (Context, Condition_Model'Result)
         and then (Condition_Model'Result.After = 0
           or else Condition_Model'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Condition_Model'Result.After, Condition_Model'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 41);
   function Primary_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts),
       Post => (Runtime => Primary_Model'Result.Count = Facts.Count
         and then Valid_Condition (Context, Primary_Model'Result)
         and then (Primary_Model'Result.After = 0
           or else Primary_Model'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Primary_Model'Result.After, Primary_Model'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 35);
   function Relation_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts),
       Post => (Runtime => Relation_Model'Result.Count = Facts.Count
         and then Valid_Condition (Context, Relation_Model'Result)
         and then (Relation_Model'Result.After = 0
           or else Relation_Model'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Relation_Model'Result.After, Relation_Model'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 38);
   function Primary_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result is
     (if Position = 0 then Invalid_Condition (Facts) else
        (declare After : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis);
                 Atom : constant Input_Result := (if After /= 0 then Invalid_Input else
                   Read_Boolean_Leaf (Text, Context, Position, Facts, Catalog, Policy, Initials));
         begin
           (if After /= 0 then
              (declare Result : constant Condition_Result (Facts.Count) := Condition_Model (Text, Context, After, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
               Close : constant Literal_Position := Take_Token (Text, Result.After, Right_Parenthesis);
               begin (if Close = 0 then Invalid_Condition (Facts) else (Result with delta After => Close)))
            elsif Atom.After /= 0 then (Facts.Count, Atom.After, Facts, Facts, Atom.Reads)
            elsif Context.Dynamic_First = 0 and then not Context.Procedure_Effects then Invalid_Condition (Facts)
            else
              (declare After_Call : constant Literal_Position :=
                 Call_After (Text, Context, Position, Names.Validity_Call, Policy.Mask);
               begin (if After_Call = 0 then Invalid_Condition (Facts) else
                 (Count => Facts.Count, After => After_Call, Reads => Scalar_Expressions.Validity_Read,
                  When_True => (Facts with delta Path => Paths.Assume_Valid (Facts.Path)),
                  When_False => (Facts with delta Path => Paths.Assume_Invalid (Facts.Path))))))));
   function Boolean_Factor_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts),
       Post => (Runtime => Boolean_Factor_Model'Result.Count = Facts.Count
         and then Valid_Condition (Context, Boolean_Factor_Model'Result)
         and then (Boolean_Factor_Model'Result.After = 0
           or else Boolean_Factor_Model'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Boolean_Factor_Model'Result.After, Boolean_Factor_Model'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 36);
   function Boolean_Relation_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts),
       Post => (Runtime => Boolean_Relation_Model'Result.Count = Facts.Count
         and then Valid_Condition (Context, Boolean_Relation_Model'Result)
         and then (Boolean_Relation_Model'Result.After = 0
           or else Boolean_Relation_Model'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Boolean_Relation_Model'Result.After, Boolean_Relation_Model'Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 37);
   function Boolean_Factor_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result is
     (declare After : constant Literal_Position := Take_Token (Text, Position, Not_Keyword);
      begin (if After = 0 then Primary_Model (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy)
        else (declare Result : constant Condition_Result (Facts.Count) :=
                Primary_Model (Text, Context, After, Facts, Initials,
              Catalog => Catalog, Policy => Policy);
              begin (Result.Count, Result.After, Result.When_False, Result.When_True, Result.Reads))));
   function Boolean_Relation_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result is
     (declare Left : constant Condition_Result (Facts.Count) :=
                Boolean_Factor_Model (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy);
              Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After);
      begin (if Left.After = 0 then Invalid_Condition (Facts)
        elsif Operator.After = 0 then Left
        elsif Operator.Operator not in Paths.Equal | Paths.Unequal then Invalid_Condition (Facts)
        else (declare Right : constant Condition_Result (Facts.Count) :=
                Boolean_Factor_Model (Text, Context, Operator.After, Facts, Initials,
              Catalog => Catalog, Policy => Policy);
              begin (if Right.After = 0 then Invalid_Condition (Facts)
                else (Facts.Count, Right.After, Facts, Facts, Scalar_Expressions.Union_Reads (Left.Reads, Right.Reads))))));
   function Relation_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result is
     (if Position = 0 then Invalid_Condition (Facts) else
        (declare
           Choice : constant Relation_Operand := Relation_Operand_At (Text, Context, Position,
              Catalog => Catalog, Policy => Policy);
           Left_Length : constant Length_Result := Length_At (Text, Context, Position, False);
           Left_Scalar : constant Scalar_Expressions.Expression_Result :=
             (if Choice /= Integer_Operand or else Left_Length.After /= 0 then Scalar_Expressions.Invalid
              else Read_Scalar_In_Flow (Text, Context, Position, Facts, Initials => Initials,
                 Mask_First => Policy.Mask.First, Mask_After => Policy.Mask.After,
                 Array_Reads => Policy.Array_Reads, Catalog => Catalog, Watch => Policy.Watch));
         begin
           (if Choice = Boolean_Operand and then Left_Length.After = 0 then
              Boolean_Relation_Model (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy)
            elsif Left_Length.After /= 0 then
              (declare
                 Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left_Length.After);
                 Right_Length : constant Length_Result := Length_At (Text, Context, Operator.After, True);
               begin
                 (if Right_Length.After <= Position then Invalid_Condition (Facts) else
                    (Count => Facts.Count, After => Right_Length.After, Reads => Scalar_Expressions.No_Reads,
                     When_True => (Facts with delta Path =>
                       Paths.Refine_Bounds (Facts.Path, Operator.Operator, Left_Length.Value, Right_Length.Value, True)),
                     When_False => (Facts with delta Path =>
                       Paths.Refine_Bounds (Facts.Path, Operator.Operator, Left_Length.Value, Right_Length.Value, False)))))
            elsif Left_Scalar.After /= 0 then
              (declare
                 Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left_Scalar.After);
                 Right_Scalar : constant Scalar_Expressions.Expression_Result :=
                   (if Operator.After = 0 then Scalar_Expressions.Invalid else
                      Read_Scalar_In_Flow (Text, Context, Operator.After, Facts, Initials => Initials,
                 Mask_First => Policy.Mask.First, Mask_After => Policy.Mask.After,
                 Array_Reads => Policy.Array_Reads, Catalog => Catalog, Watch => Policy.Watch));
               begin
                 (if Right_Scalar.After <= Position then Invalid_Condition (Facts)
                  else Scalar_Condition (Text, Context, Position, Operator.After, Facts, Left_Scalar, Right_Scalar, Operator.Operator)))
            elsif Choice = Integer_Operand or else Context.Pure then Invalid_Condition (Facts)
            elsif Choice = Character_Operand then Character_Condition (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy)
            else
              (declare Left : constant Expression_Result := Read_String_In_Flow (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
               begin
                 (if Left.After /= 0 then
                    (declare Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After);
                     begin
                       (if Operator.After = 0 or else Operator.Operator not in Paths.Equal | Paths.Unequal
                        then Invalid_Condition (Facts) else
                          (declare Right : constant Expression_Result := Read_String_In_Flow (Text, Context, Operator.After, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
                           begin
                             (if Right.After <= Position or else not (Left.Named_Seen or else Right.Named_Seen)
                                or else not Length_Intervals.Fits (Facts.Path, Summary_Of (Left))
                                or else not Length_Intervals.Fits (Facts.Path, Summary_Of (Right))
                              then Invalid_Condition (Facts) else
                                (declare Equal_Facts : constant Paths.Context :=
                                   Length_Intervals.Refine_Equal (Facts.Path, Summary_Of (Left), Summary_Of (Right));
                                 begin (Count => Facts.Count, After => Right.After, Reads => Scalar_Expressions.Union_Reads (Left.Reads, Right.Reads),
                                   When_True => (Facts with delta Path =>
                                     (if Operator.Operator = Paths.Equal then Equal_Facts else Facts.Path)),
                                   When_False => (Facts with delta Path =>
                                     (if Operator.Operator = Paths.Equal then Facts.Path else Equal_Facts))))))))
                  else Invalid_Condition (Facts))))));
   --  The producer expands xor by duplicating both operands. Excluding an xor
   --  inside either operand prevents repeated multiplication of that expansion.
   --  Scan only this expression span; comments, quoted strings and identifier
   --  substrings are not operators.
   function Xor_Free_Model
     (Text : String; Position, After : Literal_Position;
      Quoted, Comment, Word_Start : Boolean) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then After <= Text'Last + 1,
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position);
   function Xor_Free_Model
     (Text : String; Position, After : Literal_Position;
      Quoted, Comment, Word_Start : Boolean) return Boolean is
     (if Position = 0 or else Position > After then False
      elsif Position = After then True
      elsif Comment then
        Xor_Free_Model (Text, Position + 1, After, False,
          not Is_Comment_End (Text (Position)), True)
      elsif Quoted then
        (if Text (Position) = Character'Val (34) then
           (if Position + 1 < After and then Text (Position + 1) = Character'Val (34)
            then Xor_Free_Model (Text, Position + 2, After, True, False, True)
            else Xor_Free_Model (Text, Position + 1, After, False, False, True))
         else Xor_Free_Model (Text, Position + 1, After, True, False, True))
      elsif Text (Position) = '-' and then Position + 1 < After
        and then Text (Position + 1) = '-' then
        Xor_Free_Model (Text, Position + 2, After, False, True, True)
      elsif Character_Literal_After (Text, Position) /= 0
        and then Character_Literal_After (Text, Position) <= After then
        Xor_Free_Model (Text, Character_Literal_After (Text, Position), After, False, False, True)
      elsif Text (Position) = Character'Val (34) then
        Xor_Free_Model (Text, Position + 1, After, True, False, True)
      elsif Word_Start and then After - Position >= 3
        and then Lowercase (Text (Position)) = 'x'
        and then Lowercase (Text (Position + 1)) = 'o'
        and then Lowercase (Text (Position + 2)) = 'r'
        and then (Position + 3 = After
          or else not Is_Identifier_Character (Text (Position + 3))) then False
      else Xor_Free_Model (Text, Position + 1, After, False, False,
        not Is_Identifier_Character (Text (Position))));

   function Xor_Free (Text : String; First, After : Literal_Position) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then First <= Text'Last + 1 and then After <= Text'Last + 1,
       Post => (Static => Xor_Free'Result =
         Xor_Free_Model (Text, First, After, False, False, True));
   function Xor_Free (Text : String; First, After : Literal_Position) return Boolean is
      Position : Literal_Position := First;
      Quoted, Comment : Boolean := False;
      Word_Start : Boolean := True;
   begin
      if First = 0 or else First > After then return False; end if;
      while Position < After loop
         pragma Loop_Invariant (Position in First .. After);
         pragma Loop_Invariant (Static =>
           Xor_Free_Model (Text, First, After, False, False, True) =
             Xor_Free_Model (Text, Position, After, Quoted, Comment, Word_Start));
         pragma Loop_Variant (Increases => Position);
         if Comment then
            Comment := not Is_Comment_End (Text (Position));
            Quoted := False;
            Word_Start := True;
            Position := Position + 1;
         elsif Quoted then
            if Text (Position) = Character'Val (34) then
               if Position + 1 < After and then Text (Position + 1) = Character'Val (34) then
                  Position := Position + 2;
               else
                  Quoted := False;
                  Position := Position + 1;
               end if;
            else
               Position := Position + 1;
            end if;
            Word_Start := True;
         elsif Text (Position) = '-' and then Position + 1 < After
           and then Text (Position + 1) = '-' then
            Comment := True;
            Word_Start := True;
            Position := Position + 2;
         elsif Character_Literal_After (Text, Position) /= 0
           and then Character_Literal_After (Text, Position) <= After then
            Position := Character_Literal_After (Text, Position);
            Word_Start := True;
         elsif Text (Position) = Character'Val (34) then
            Quoted := True;
            Word_Start := True;
            Position := Position + 1;
         elsif Word_Start and then After - Position >= 3
           and then Lowercase (Text (Position)) = 'x'
           and then Lowercase (Text (Position + 1)) = 'o'
           and then Lowercase (Text (Position + 2)) = 'r'
           and then (Position + 3 = After
             or else not Is_Identifier_Character (Text (Position + 3))) then
            return False;
         else
            Word_Start := not Is_Identifier_Character (Text (Position));
            Position := Position + 1;
         end if;
      end loop;
      return True;
   end Xor_Free;

   type Chain_Kind is (No_Chain, Short_And, Short_Or, Eager_And, Eager_Or, Eager_Xor);
   function Chain_Token (Text : String; Position : Literal_Position) return Chain_Kind
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1;
   function Chain_Token (Text : String; Position : Literal_Position) return Chain_Kind is
     (if Take_Token (Text, Position, And_Keyword) /= 0 then
        (if Take_Token (Text, Take_Token (Text, Position, And_Keyword), Then_Keyword) /= 0
         then Short_And else Eager_And)
      elsif Take_Token (Text, Position, Or_Keyword) /= 0 then
        (if Take_Token (Text, Take_Token (Text, Position, Or_Keyword), Else_Keyword) /= 0
         then Short_Or else Eager_Or)
      elsif Take_Token (Text, Position, Xor_Keyword) /= 0 then Eager_Xor
      else No_Chain);
   function Chain_After (Text : String; Position : Literal_Position; Operator : Chain_Kind)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Operator /= No_Chain,
       Post => Chain_After'Result = 0 or else Chain_After'Result in Position + 1 .. Text'Last + 1;
   function Chain_After (Text : String; Position : Literal_Position; Operator : Chain_Kind)
      return Literal_Position is
     (case Operator is
        when No_Chain => 0,
        when Short_And => Take_Token (Text, Take_Token (Text, Position, And_Keyword), Then_Keyword),
        when Short_Or => Take_Token (Text, Take_Token (Text, Position, Or_Keyword), Else_Keyword),
        when Eager_And => Take_Token (Text, Position, And_Keyword),
        when Eager_Or => Take_Token (Text, Position, Or_Keyword),
        when Eager_Xor => Take_Token (Text, Position, Xor_Keyword));

   function Condition_Tail
     (Text : String; Context : Body_Context; Result : Condition_Result;
      Operator : Chain_Kind; Chained : Boolean; Incoming : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Original_Start : Literal_Position;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Condition_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Result.After <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Condition (Context, Result) and then Operator /= No_Chain
         and then Valid_Flow (Context, Incoming) and then Incoming.Count = Result.Count
         and then Original_Start <= Text'Last + 1,
       Post => (Runtime => Condition_Tail'Result.Count = Result.Count
         and then Valid_Condition (Context, Condition_Tail'Result)
         and then (Condition_Tail'Result.After = 0
           or else Condition_Tail'Result.After in Result.After .. Text'Last + 1),
         Static => (if Valid_Read_Effect (Catalog, Policy.Watch, Result.Reads) then
           Valid_Result_Reads (Catalog, Policy.Watch, Condition_Tail'Result.After, Condition_Tail'Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Result.After, Decreases => 39);
   function Condition_Tail
     (Text : String; Context : Body_Context; Result : Condition_Result;
      Operator : Chain_Kind; Chained : Boolean; Incoming : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Original_Start : Literal_Position;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Condition_Result is
     (if Result.After = 0 then Invalid_Condition (Result.When_True) else
        (declare Selected : constant Chain_Kind := Chain_Token (Text, Result.After);
         begin
           (if Selected = No_Chain then Result
            elsif (Chained and then Operator /= Selected)
              or else (Selected = Eager_Xor
                and then not Xor_Free (Text, Original_Start, Result.After))
            then Invalid_Condition (Result.When_True)
            else
              (declare After : constant Literal_Position := Chain_After (Text, Result.After, Selected);
               begin
                 (if After = 0 then Invalid_Condition (Result.When_True) else
                    (declare Right : constant Condition_Result (Result.Count) := Relation_Model (Text, Context, After,
                       (if Selected = Short_And then Result.When_True
                        elsif Selected = Short_Or then Result.When_False else Incoming), Initials => Initials,
              Catalog => Catalog, Policy => Policy);
                     begin
                       (if Right.After = 0 or else (Selected = Eager_Xor
                         and then not Xor_Free (Text, After, Right.After)) then Invalid_Condition (Result.When_True) else
                          Condition_Tail (Text, Context,
                            (if Selected = Short_And then
                               (Result.Count, Right.After, Right.When_True, Joined (Result.When_False, Right.When_False), Model_Union_Reads (Catalog, Policy.Watch, Result.Reads, Right.Reads))
                             elsif Selected = Short_Or then
                               (Result.Count, Right.After, Joined (Result.When_True, Right.When_True), Right.When_False, Model_Union_Reads (Catalog, Policy.Watch, Result.Reads, Right.Reads))
                             else (Result.Count, Right.After, Incoming, Incoming, Model_Union_Reads (Catalog, Policy.Watch, Result.Reads, Right.Reads))),
                            Selected, True, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy))))))));
   function Condition_Model
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
      return Condition_Result is
     (declare Result : constant Condition_Result (Facts.Count) := Relation_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
      begin (if Result.After = 0 then Invalid_Condition (Facts) else
        (declare Final : constant Condition_Result (Facts.Count) :=
           Condition_Tail (Text, Context, Result, Short_And, False, Initials => Initials, Incoming => Facts, Original_Start => Position,
              Catalog => Catalog, Policy => Policy);
         begin (if Final.After = 0 then Invalid_Condition (Facts) else Final))));
   procedure Read_Condition_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts) and then Result.Count = Facts.Count,
       Post => (Runtime => Valid_Condition (Context, Result)
         and then (Result.After = 0 or else Result.After in Position + 1 .. Text'Last + 1),
         Static => Result = Condition_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy)
           and then Valid_Result_Reads (Catalog, Policy.Watch, Result.After, Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 42);
   procedure Read_Primary_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts) and then Result.Count = Facts.Count,
       Post => (Runtime => Valid_Condition (Context, Result)
         and then (Result.After = 0 or else Result.After in Position + 1 .. Text'Last + 1),
         Static => Result = Primary_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy)
           and then Valid_Result_Reads (Catalog, Policy.Watch, Result.After, Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 36);
   procedure Read_Relation_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts) and then Result.Count = Facts.Count,
       Post => (Runtime => Valid_Condition (Context, Result)
         and then (Result.After = 0 or else Result.After in Position + 1 .. Text'Last + 1),
         Static => Result = Relation_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy)
           and then Valid_Result_Reads (Catalog, Policy.Watch, Result.After, Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 39);
   procedure Read_Chain_Into
     (Text : String; Context : Body_Context; Result : in out Condition_Result; Incoming : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Original_Start : Literal_Position;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Result.After in 1 .. Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Condition (Context, Result)
         and then Valid_Flow (Context, Incoming) and then Incoming.Count = Result.Count
         and then Original_Start <= Text'Last + 1
         and then Chain_Token (Text, Result.After) /= No_Chain,
       Post => (Runtime => Valid_Condition (Context, Result)
         and then (Result.After = 0 or else Result.After in Result.After'Old .. Text'Last + 1),
         Static => Result = Condition_Tail (Text, Context, Result'Old, Short_And, False, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy)
           and then (if Valid_Read_Effect (Catalog, Policy.Watch, Result.Reads'Old) then
           Valid_Result_Reads (Catalog, Policy.Watch, Result.After, Result.Reads))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Result.After, Decreases => 40);
   procedure Read_Primary_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) is
      After : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis);
      Atom : constant Input_Result := (if Position = 0 or else After /= 0 then Invalid_Input else
        Read_Boolean_Leaf (Text, Context, Position, Facts, Catalog, Policy, Initials));
      Expected : constant Condition_Result (Facts.Count) := Primary_Model
        (Text, Context, Position, Facts, Initials => Initials, Catalog => Catalog, Policy => Policy)
        with Ghost => Static;
   begin
      if Position = 0 then
         Invalidate_Condition (Facts, Result);
         pragma Assert (Static => Same_Condition (Expected, Invalid_Condition (Facts)));
         Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
         --  Invalid input.
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
      elsif After /= 0 then
         declare
            --  Name the recursive model input and the closing cursor before
            --  transporting either through the caller's mutable result.
            Inner : constant Condition_Result (Facts.Count) :=
              Condition_Model (Text, Context, After, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy) with Ghost => Static;
            Close : constant Literal_Position :=
              Take_Token (Text, Inner.After, Right_Parenthesis) with Ghost => Static;
         begin
            --  Discharge the selected model branch before the runtime call.
            --  Logical equality retains nested array bounds as well as values.
            pragma Assert (Static => Same_Condition
              (Expected,
               (if Close = 0 then Invalid_Condition (Facts)
                else (Inner with delta After => Close))));
            pragma Assert (Static => Expected.After = Close);

            --  Grouping forwards the caller's buffer; no runtime vector is local.
            Read_Condition_Into (Text, Context, After, Facts, Result, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
            pragma Assert (Static => Result = Condition_Model (Text, Context, After, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy));
            pragma Assert (Static => Result = Inner);
            Lemma_Condition_Equality (Result, Inner);
            pragma Assert (Static => Same_Condition (Result, Inner));
            Result.After := Take_Token (Text, Result.After, Right_Parenthesis);
            pragma Assert (Static => Result.After = Close);
            if Result.After = 0 then
               Invalidate_Condition (Facts, Result);
               Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
               pragma Assert (Static => Same_Condition (Result, Invalid_Condition (Facts)));
            else
               pragma Assert (Static => Result =
                 (Condition_Model (Text, Context, After, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy) with delta After => Result.After));
               pragma Assert (Static => Same_Flow (Result.When_True, Inner.When_True));
               pragma Assert (Static => Same_Flow (Result.When_False, Inner.When_False));
               pragma Assert (Static => Same_Condition (Result, (Inner with delta After => Close)));
            end if;
            pragma Assert (Static => Same_Condition (Result, Expected));
            pragma Assert (Static => Result = Expected);
            pragma Assert (Static => Result = Primary_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy));
         end;
         --  Parenthesized condition.
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
      elsif Atom.After /= 0 then
         pragma Assert (Static => Same_Condition (Expected, (Facts.Count, Atom.After, Facts, Facts, Atom.Reads)));
         Result.After := Atom.After;
         Result.When_True := Facts;
         Result.When_False := Facts;
         Result.Reads := Atom.Reads;
         pragma Assert (Static => Same_Condition (Result, (Facts.Count, Atom.After, Facts, Facts, Atom.Reads)));
         pragma Assert (Static => Result = Primary_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy));
      elsif Context.Dynamic_First = 0 and then not Context.Procedure_Effects then
         Invalidate_Condition (Facts, Result);
         pragma Assert (Static => Same_Condition (Expected, Invalid_Condition (Facts)));
         Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
         --  No dynamic argument context.
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
      else
         --  Only a resolved runtime predicate contributes a validity read.
         Result.After := Call_After (Text, Context, Position, Names.Validity_Call, Policy.Mask);
         pragma Assert (Static => Same_Condition (Expected,
           (if Result.After = 0 then Invalid_Condition (Facts) else
              (Count => Facts.Count, After => Result.After, Reads => Scalar_Expressions.Validity_Read,
               When_True => (Facts with delta Path => Paths.Assume_Valid (Facts.Path)),
               When_False => (Facts with delta Path => Paths.Assume_Invalid (Facts.Path))))));
         Result.When_True := Facts;
         Result.When_False := Facts;
         if Result.After = 0 then
            Invalidate_Condition (Facts, Result);
            Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
         else
            Result.Reads := Scalar_Expressions.Validity_Read;
            Result.When_True.Path := Paths.Assume_Valid (Facts.Path);
            Result.When_False.Path := Paths.Assume_Invalid (Facts.Path);
            Lemma_Flow_Equality (Result.When_True, (Facts with delta Path => Paths.Assume_Valid (Facts.Path)));
            Lemma_Flow_Equality (Result.When_False, (Facts with delta Path => Paths.Assume_Invalid (Facts.Path)));
            pragma Assert (Static => Same_Condition (Result,
              (Count => Facts.Count, After => Result.After, Reads => Scalar_Expressions.Validity_Read,
               When_True => (Facts with delta Path => Paths.Assume_Valid (Facts.Path)),
               When_False => (Facts with delta Path => Paths.Assume_Invalid (Facts.Path)))));
         end if;
         pragma Assert (Static => Same_Condition (Result, Expected));
         pragma Assert (Static => Result = Primary_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy));
         --  Input validity predicate.
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
      end if;
   end Read_Primary_Into;
   procedure Read_Boolean_Factor_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts) and then Result.Count = Facts.Count,
       Post => (Runtime => Valid_Condition (Context, Result)
         and then (Result.After = 0 or else Result.After in Position + 1 .. Text'Last + 1),
         Static => Result = Boolean_Factor_Model (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy)
           and then Valid_Result_Reads (Catalog, Policy.Watch, Result.After, Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 37);
   procedure Read_Boolean_Relation_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)
         and then Valid_Flow (Context, Facts) and then Result.Count = Facts.Count,
       Post => (Runtime => Valid_Condition (Context, Result)
         and then (Result.After = 0 or else Result.After in Position + 1 .. Text'Last + 1),
         Static => Result = Boolean_Relation_Model (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy)
           and then Valid_Result_Reads (Catalog, Policy.Watch, Result.After, Result.Reads)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 38);
   procedure Read_Boolean_Factor_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) is
      After : constant Literal_Position := Take_Token (Text, Position, Not_Keyword);
      Temporary_Path : Paths.Context;
      Temporary_Value : Scalars.Interval;
      Expected : constant Condition_Result (Facts.Count) :=
        Boolean_Factor_Model (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy) with Ghost => Static;
   begin
      if After = 0 then
         Read_Primary_Into (Text, Context, Position, Facts, Result, Initials,
              Catalog => Catalog, Policy => Policy);
      else
         declare
            Inner : constant Condition_Result (Facts.Count) :=
              Primary_Model (Text, Context, After, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy) with Ghost => Static;
         begin
            --  Establish the selected model branch before changing the buffer.
            pragma Assert (Static => Same_Condition
              (Expected, (Facts.Count, Inner.After, Inner.When_False, Inner.When_True, Inner.Reads)));
            Read_Primary_Into (Text, Context, After, Facts, Result, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
            Lemma_Condition_Equality (Result, Inner);
            Temporary_Path := Result.When_True.Path;
            Result.When_True.Path := Result.When_False.Path;
            Result.When_False.Path := Temporary_Path;
            for Index in Facts.Values'Range loop
               pragma Loop_Invariant (Static => Valid_Condition (Context, Result));
               pragma Loop_Invariant
                 (Static => (for all Done in Facts.Values'First .. Index - 1 =>
                   Result.When_True.Values (Done) = Result'Loop_Entry.When_False.Values (Done)
                   and then Result.When_False.Values (Done) = Result'Loop_Entry.When_True.Values (Done)));
               pragma Loop_Invariant
                 (Static => (for all Pending in Index .. Facts.Values'Last =>
                   Result.When_True.Values (Pending) = Result'Loop_Entry.When_True.Values (Pending)
                   and then Result.When_False.Values (Pending) = Result'Loop_Entry.When_False.Values (Pending)));
               pragma Loop_Invariant (Static => Result.After = Inner.After);
               pragma Loop_Invariant (Static => Same_Path (Result.When_True.Path, Inner.When_False.Path));
               pragma Loop_Invariant (Static => Same_Path (Result.When_False.Path, Inner.When_True.Path));
               pragma Loop_Invariant
                 (Static => (for all Done in Facts.Values'First .. Index - 1 =>
                   Same_Interval (Result.When_True.Values (Done), Inner.When_False.Values (Done))
                   and then Same_Interval (Result.When_False.Values (Done), Inner.When_True.Values (Done))));
               pragma Loop_Invariant
                 (Static => (for all Pending in Index .. Facts.Values'Last =>
                   Same_Interval (Result.When_True.Values (Pending), Inner.When_True.Values (Pending))
                   and then Same_Interval (Result.When_False.Values (Pending), Inner.When_False.Values (Pending))));
               Temporary_Value := Result.When_True.Values (Index);
               Result.When_True.Values (Index) := Result.When_False.Values (Index);
               Result.When_False.Values (Index) := Temporary_Value;
            end loop;
            pragma Assert (Static => Same_Values (Result.When_True.Values, Inner.When_False.Values));
            pragma Assert (Static => Same_Values (Result.When_False.Values, Inner.When_True.Values));
            pragma Assert (Static => Same_Flow (Result.When_True, Inner.When_False));
            pragma Assert (Static => Same_Flow (Result.When_False, Inner.When_True));
            pragma Assert (Static => Same_Condition
              (Result, (Facts.Count, Inner.After, Inner.When_False, Inner.When_True, Inner.Reads)));
            pragma Assert (Static => Same_Condition (Result, Expected));
         end;
         --  Negation: isolate both flow-validity obligations at this branch exit.
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
         pragma Assert (Static => Result = Expected);
      end if;
   end Read_Boolean_Factor_Into;
   procedure Read_Boolean_Relation_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) is
      Operator : Comparison_Result;
      Expected : constant Condition_Result (Facts.Count) :=
        Boolean_Relation_Model (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy) with Ghost => Static;
   begin
      Lemma_Condition_Equality
        (Expected, Boolean_Relation_Model (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy));
      Read_Boolean_Factor_Into (Text, Context, Position, Facts, Result, Initials,
              Catalog => Catalog, Policy => Policy);
      Lemma_Condition_Equality
        (Result, Boolean_Factor_Model (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy));
      if Result.After = 0 then
         pragma Assert (Static => Same_Condition (Expected, Invalid_Condition (Facts)));
         Invalidate_Condition (Facts, Result);
         Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
         pragma Assert (Static => Same_Condition (Result, Expected));
         return;
      end if;
      Operator := Scalar_Comparison_At (Text, Result.After);
      if Operator.After = 0 then
         pragma Assert (Static => Same_Condition (Result, Expected));
         return;
      end if;
      if Operator.Operator not in Paths.Equal | Paths.Unequal then
         pragma Assert (Static => Same_Condition (Expected, Invalid_Condition (Facts)));
         Invalidate_Condition (Facts, Result);
         Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
         pragma Assert (Static => Same_Condition (Result, Expected));
         return;
      end if;
      declare
         Left_Reads : constant Scalar_Expressions.Read_Effect := Result.Reads;
         Right_Model : constant Condition_Result (Facts.Count) :=
           Boolean_Factor_Model (Text, Context, Operator.After, Facts, Initials,
              Catalog => Catalog, Policy => Policy) with Ghost => Static;
         Branch_Result : constant Condition_Result (Facts.Count) :=
           (if Right_Model.After = 0 then Invalid_Condition (Facts)
            else (Facts.Count, Right_Model.After, Facts, Facts, Scalar_Expressions.Union_Reads (Left_Reads, Right_Model.Reads))) with Ghost => Static;
      begin
         Lemma_Condition_Equality
           (Right_Model, Boolean_Factor_Model (Text, Context, Operator.After, Facts, Initials,
              Catalog => Catalog, Policy => Policy));
         Lemma_Condition_Equality
           (Branch_Result, (if Right_Model.After = 0 then Invalid_Condition (Facts)
                            else (Facts.Count, Right_Model.After, Facts, Facts, Scalar_Expressions.Union_Reads (Left_Reads, Right_Model.Reads))));
         pragma Assert (Static => Same_Condition (Expected, Branch_Result));
         Read_Boolean_Factor_Into (Text, Context, Operator.After, Facts, Result, Initials,
              Catalog => Catalog, Policy => Policy);
         Lemma_Condition_Equality
           (Result, Boolean_Factor_Model (Text, Context, Operator.After, Facts, Initials,
              Catalog => Catalog, Policy => Policy));
         pragma Assert (Static => Same_Condition (Result, Right_Model));
         if Result.After = 0 then
            Invalidate_Condition (Facts, Result);
            Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
         else
            Result.Reads := Scalar_Expressions.Union_Reads (Left_Reads, Result.Reads);
            Result.When_True := Facts;
            Result.When_False := Facts;
         end if;
         pragma Assert (Static => Same_Condition (Result, Branch_Result));
      end;
      pragma Assert (Static => Same_Condition (Result, Expected));
   end Read_Boolean_Relation_Into;
   procedure Read_Relation_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) is
      Choice : constant Relation_Operand := Relation_Operand_At (Text, Context, Position,
              Catalog => Catalog, Policy => Policy);
      Left_Length : constant Length_Result := Length_At (Text, Context, Position, False);
      Left_Scalar : constant Scalar_Expressions.Expression_Result :=
        (if Position = 0 or else Choice /= Integer_Operand or else Left_Length.After /= 0 then Scalar_Expressions.Invalid
         else Read_Scalar_In_Flow (Text, Context, Position, Facts, Initials => Initials,
                 Mask_First => Policy.Mask.First, Mask_After => Policy.Mask.After,
                 Array_Reads => Policy.Array_Reads, Catalog => Catalog, Watch => Policy.Watch));
      Expected : constant Condition_Result (Facts.Count) :=
        Relation_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy) with Ghost => Static;
   begin
      Lemma_Condition_Equality
        (Expected, Relation_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy));
      if Position = 0 then
         Invalidate_Condition (Facts, Result);
         --  Invalid input: isolate both flow-validity obligations at this branch exit.
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
         pragma Assert (Static => Result = Expected);
         Lemma_Condition_Equality (Result, Expected);
      elsif Choice = Boolean_Operand and then Left_Length.After = 0 then
         Read_Boolean_Relation_Into (Text, Context, Position, Facts, Result, Initials,
              Catalog => Catalog, Policy => Policy);
         pragma Assert (Static => Result = Expected);
         Lemma_Condition_Equality (Result, Expected);
      elsif Left_Length.After /= 0 then
         declare
            Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left_Length.After);
            Right_Length : constant Length_Result := Length_At (Text, Context, Operator.After, True);
            Branch_Result : constant Condition_Result (Facts.Count) :=
              (if Right_Length.After <= Position then Invalid_Condition (Facts) else
                 (Count => Facts.Count, After => Right_Length.After, Reads => Scalar_Expressions.No_Reads,
                  When_True => (Facts with delta Path =>
                    Paths.Refine_Bounds (Facts.Path, Operator.Operator, Left_Length.Value, Right_Length.Value, True)),
                  When_False => (Facts with delta Path =>
                    Paths.Refine_Bounds (Facts.Path, Operator.Operator, Left_Length.Value, Right_Length.Value, False))))
              with Ghost => Static;
         begin
            pragma Assert (Static => Same_Condition (Expected, Branch_Result));
            if Right_Length.After <= Position then
               Invalidate_Condition (Facts, Result);
               Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
            else
               Result.After := Right_Length.After;
               Result.Reads := Scalar_Expressions.No_Reads;
               Result.When_True := Facts;
               Result.When_False := Facts;
               Result.When_True.Path := Paths.Refine_Bounds
                 (Facts.Path, Operator.Operator, Left_Length.Value, Right_Length.Value, True);
               Result.When_False.Path := Paths.Refine_Bounds
                 (Facts.Path, Operator.Operator, Left_Length.Value, Right_Length.Value, False);
            end if;
            pragma Assert (Static => Same_Condition (Result, Branch_Result));
            pragma Assert (Static => Same_Condition (Result, Expected));
         end;
         --  Length comparison: isolate both flow-validity obligations at this branch exit.
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
         pragma Assert (Static => Result = Expected);
         Lemma_Condition_Equality (Result, Expected);
      elsif Left_Scalar.After /= 0 then
         declare
            Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left_Scalar.After);
            Right_Scalar : constant Scalar_Expressions.Expression_Result :=
              (if Operator.After = 0 then Scalar_Expressions.Invalid else
                 Read_Scalar_In_Flow (Text, Context, Operator.After, Facts, Initials => Initials,
                 Mask_First => Policy.Mask.First, Mask_After => Policy.Mask.After,
                 Array_Reads => Policy.Array_Reads, Catalog => Catalog, Watch => Policy.Watch));
            Left_Target : constant Scalar_Expressions.Binding_Count := Bare_Target (Text, Context, Position, Left_Scalar.After);
            Right_Target : constant Scalar_Expressions.Binding_Count := Bare_Target (Text, Context, Operator.After, Right_Scalar.After);
            Target : Scalar_Expressions.Binding_Count := 0;
            Selected : Scalars.Comparison := Scalar_Operator (Operator.Operator);
            Threshold : Scalars.Value := Right_Scalar.Bounds.Lower;
            Branch_Result : constant Condition_Result (Facts.Count) :=
              (if Right_Scalar.After <= Position then Invalid_Condition (Facts) else
                 Scalar_Condition
                   (Text, Context, Position, Operator.After, Facts, Left_Scalar, Right_Scalar, Operator.Operator))
              with Ghost => Static;
         begin
            pragma Assert (Static => Same_Condition (Expected, Branch_Result));
            if Right_Scalar.After <= Position then
               Invalidate_Condition (Facts, Result);
               Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
            else
               Result.After := Right_Scalar.After;
               Result.Reads := Scalar_Expressions.Union_Reads (Left_Scalar.Reads, Right_Scalar.Reads);
               Result.When_True := Facts;
               Result.When_False := Facts;
               if Left_Target /= 0 and then Right_Scalar.Static
                 and then Right_Scalar.Bounds.Lower = Right_Scalar.Bounds.Upper
               then
                  Target := Left_Target;
               elsif Right_Target /= 0 and then Left_Scalar.Static
                 and then Left_Scalar.Bounds.Lower = Left_Scalar.Bounds.Upper
               then
                  Target := Right_Target;
                  Selected := Scalars.Swap (Selected);
                  Threshold := Left_Scalar.Bounds.Lower;
               end if;
               if Target /= 0 then
                  Refine_Slot_Into (Result.When_True, Target, Selected, Threshold, True);
                  pragma Assert (Static =>
                    Result.When_True = Refined_Flow (Facts, Target, Selected, Threshold, True));
                  Lemma_Flow_Equality
                    (Result.When_True, Refined_Flow (Facts, Target, Selected, Threshold, True));
                  Lemma_Flow_Equality (Result.When_False, Facts);
                  Refine_Slot_Into (Result.When_False, Target, Selected, Threshold, False);
                  pragma Assert (Static =>
                    Result.When_False = Refined_Flow (Facts, Target, Selected, Threshold, False));
               else
                  pragma Assert (Static =>
                    Result.When_True = Refined_Flow (Facts, Target, Selected, Threshold, True));
                  Lemma_Flow_Equality
                    (Result.When_True, Refined_Flow (Facts, Target, Selected, Threshold, True));
               end if;
               pragma Assert (Static =>
                 Result.When_True = Refined_Flow (Facts, Target, Selected, Threshold, True));
               Lemma_Flow_Equality
                 (Result.When_True, Refined_Flow (Facts, Target, Selected, Threshold, True));
               pragma Assert (Static => Same_Flow
                 (Result.When_True, Refined_Flow (Facts, Target, Selected, Threshold, True)));
               pragma Assert (Static =>
                 Result.When_False = Refined_Flow (Facts, Target, Selected, Threshold, False));
               Lemma_Flow_Equality
                 (Result.When_False, Refined_Flow (Facts, Target, Selected, Threshold, False));
               pragma Assert (Static => Same_Flow
                 (Result.When_False, Refined_Flow (Facts, Target, Selected, Threshold, False)));
               pragma Assert (Static => Result =
                 Scalar_Condition
                   (Text, Context, Position, Operator.After, Facts, Left_Scalar, Right_Scalar, Operator.Operator));
               Lemma_Condition_Equality (Result,
                 Scalar_Condition
                   (Text, Context, Position, Operator.After, Facts, Left_Scalar, Right_Scalar, Operator.Operator));
               pragma Assert (Static => Same_Condition (Result,
                 Scalar_Condition
                   (Text, Context, Position, Operator.After, Facts, Left_Scalar, Right_Scalar, Operator.Operator)));
            end if;
            pragma Assert (Static => Same_Condition (Result, Branch_Result));
            pragma Assert (Static => Same_Condition (Result, Expected));
         end;
         --  Scalar comparison: isolate both flow-validity obligations at this branch exit.
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
         pragma Assert (Static => Result = Expected);
         Lemma_Condition_Equality (Result, Expected);
      elsif Choice = Integer_Operand or else Context.Pure then
         Invalidate_Condition (Facts, Result);
         pragma Assert (Static => Result = Expected);
         Lemma_Condition_Equality (Result, Expected);
      elsif Choice = Character_Operand then
         Result := Character_Condition (Text, Context, Position, Facts, Initials,
              Catalog => Catalog, Policy => Policy);
         pragma Assert (Static => Result = Expected);
         Lemma_Condition_Equality (Result, Expected);
      else
         declare Left : constant Expression_Result := Read_String_In_Flow (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
         begin
            if Left.After /= 0 then
               declare Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After);
               begin
                  if Operator.After = 0 or else Operator.Operator not in Paths.Equal | Paths.Unequal then
                     pragma Assert (Static => Same_Condition (Expected, Invalid_Condition (Facts)));
                     Invalidate_Condition (Facts, Result);
                     Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
                  else
                     declare Right : constant Expression_Result := Read_String_In_Flow (Text, Context, Operator.After, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
                     begin
                        if Right.After <= Position or else not (Left.Named_Seen or else Right.Named_Seen)
                          or else not Length_Intervals.Fits (Facts.Path, Summary_Of (Left))
                          or else not Length_Intervals.Fits (Facts.Path, Summary_Of (Right))
                        then
                           pragma Assert (Static => Same_Condition (Expected, Invalid_Condition (Facts)));
                           Invalidate_Condition (Facts, Result);
                           Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
                        else
                           pragma Assert (Static => Same_Condition (Expected,
                             (Count => Facts.Count, After => Right.After, Reads => Scalar_Expressions.Union_Reads (Left.Reads, Right.Reads),
                              When_True => (Facts with delta Path =>
                                (if Operator.Operator = Paths.Equal then
                                   Length_Intervals.Refine_Equal (Facts.Path, Summary_Of (Left), Summary_Of (Right))
                                 else Facts.Path)),
                              When_False => (Facts with delta Path =>
                                (if Operator.Operator = Paths.Equal then Facts.Path else
                                   Length_Intervals.Refine_Equal (Facts.Path, Summary_Of (Left), Summary_Of (Right)))))));
                           Result.After := Right.After;
                           Result.Reads := Scalar_Expressions.Union_Reads (Left.Reads, Right.Reads);
                           Result.When_True := Facts;
                           Result.When_False := Facts;
                           if Operator.Operator = Paths.Equal then
                              Result.When_True.Path := Length_Intervals.Refine_Equal (Facts.Path, Summary_Of (Left), Summary_Of (Right));
                           else
                              Result.When_False.Path := Length_Intervals.Refine_Equal (Facts.Path, Summary_Of (Left), Summary_Of (Right));
                           end if;
                           pragma Assert (Static => Same_Condition (Result, Expected));
                        end if;
                     end;
                  end if;
               end;
            else
               Invalidate_Condition (Facts, Result);
               Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
            end if;
            pragma Assert (Static => Same_Condition (Result, Expected));
         end;
         --  String comparison or primary: isolate both flow-validity obligations at this branch exit.
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
         pragma Assert (Static => Result = Expected);
         Lemma_Condition_Equality (Result, Expected);
      end if;
      pragma Assert (Static => Result = Relation_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy));
   end Read_Relation_Into;
   procedure Read_Chain_Into
     (Text : String; Context : Body_Context; Result : in out Condition_Result; Incoming : Scalar_Flow;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Original_Start : Literal_Position;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) is
      Active_Count : constant Scalar_Expressions.Binding_Count := Result.Count;
      Right : Condition_Result (Active_Count);
      Operator : Chain_Kind := Short_And;
      Chained : Boolean := False;
      Selected : Chain_Kind;
      After : Literal_Position;
   begin
      loop
         pragma Loop_Invariant (Result.After in 1 .. Text'Last + 1);
         pragma Loop_Invariant (Valid_Condition (Context, Result));
         pragma Loop_Invariant (Operator /= No_Chain);
         pragma Loop_Invariant (Static => (if Valid_Read_Effect (Catalog, Policy.Watch, Result'Loop_Entry.Reads)
           then Valid_Read_Effect (Catalog, Policy.Watch, Result.Reads)));
         pragma Loop_Invariant (Result.After >= Result'Loop_Entry.After);
         pragma Loop_Invariant (Static =>
           Condition_Tail (Text, Context, Result'Loop_Entry, Short_And, False, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy) =
             Condition_Tail (Text, Context, Result, Operator, Chained, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy));
         pragma Loop_Invariant (Static => Same_Condition
           (Condition_Tail (Text, Context, Result'Loop_Entry, Short_And, False, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy),
            Condition_Tail (Text, Context, Result, Operator, Chained, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy)));
         pragma Loop_Variant (Increases => Result.After);
         declare
            Before : constant Condition_Result (Active_Count) := Result with Ghost => Static;
            Tail : constant Condition_Result (Active_Count) :=
              Condition_Tail (Text, Context, Before, Operator, Chained, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy) with Ghost => Static;
         begin
            --  The checked logical equality retains the bounds of every array
            --  when the saved input is substituted into a model application.
            pragma Assert (Static => Same_Condition (Result, Before));
            Selected := Chain_Token (Text, Result.After);
            if Selected = No_Chain then
               pragma Assert (Static => Tail = Before);
               pragma Assert (Static => Same_Condition (Tail, Result));
               pragma Assert (Static =>
                 Condition_Tail (Text, Context, Before, Operator, Chained, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy) = Before);
               exit;
            end if;
            if (Chained and then Operator /= Selected)
              or else (Selected = Eager_Xor
                and then not Xor_Free (Text, Original_Start, Result.After)) then
               Result.After := 0;
               Result.Reads := Scalar_Expressions.No_Reads;
               Result.When_True.Path := Paths.Empty_Context;
               Result.When_False := Result.When_True;
               pragma Assert (Static => Result = Invalid_Condition (Before.When_True));
               pragma Assert (Static => Tail = Invalid_Condition (Before.When_True));
               pragma Assert (Static => Same_Condition (Result, Tail));
               pragma Assert (Static =>
                 Result = Condition_Tail (Text, Context, Before, Operator, Chained, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy));
               return;
            end if;
            After := Chain_After (Text, Result.After, Selected);
            if After = 0 then
               Result.After := 0;
               Result.Reads := Scalar_Expressions.No_Reads;
               Result.When_True.Path := Paths.Empty_Context;
               Result.When_False := Result.When_True;
               pragma Assert (Static => Result = Invalid_Condition (Before.When_True));
               pragma Assert (Static => Tail = Invalid_Condition (Before.When_True));
               pragma Assert (Static => Same_Condition (Result, Tail));
               pragma Assert (Static =>
                 Result = Condition_Tail (Text, Context, Before, Operator, Chained, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy));
               return;
            end if;
            declare
               Right_Model : constant Condition_Result (Active_Count) :=
                 Relation_Model (Text, Context, After,
                   (if Selected = Short_And then Before.When_True
                    elsif Selected = Short_Or then Before.When_False else Incoming), Initials => Initials,
              Catalog => Catalog, Policy => Policy)
                 with Ghost => Static;
            begin
               --  Transport the ghost initializer before selecting a runtime input.
               Lemma_Condition_Equality
                 (Right_Model, Relation_Model (Text, Context, After,
                   (if Selected = Short_And then Before.When_True
                    elsif Selected = Short_Or then Before.When_False else Incoming), Initials => Initials,
              Catalog => Catalog, Policy => Policy));
               if Selected = Short_And then
                  pragma Assert (Static => Same_Flow (Result.When_True, Before.When_True));
                  pragma Assert (Static => Same_Condition
                    (Right_Model, Relation_Model (Text, Context, After, Result.When_True, Initials => Initials,
              Catalog => Catalog, Policy => Policy)));
                  Read_Relation_Into (Text, Context, After, Result.When_True, Right, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
                  Lemma_Condition_Equality
                    (Right, Relation_Model (Text, Context, After, Result.When_True, Initials => Initials,
              Catalog => Catalog, Policy => Policy));
                  pragma Assert (Static => Same_Condition (Right, Right_Model));
               elsif Selected = Short_Or then
                  pragma Assert (Static => Same_Flow (Result.When_False, Before.When_False));
                  pragma Assert (Static => Same_Condition
                    (Right_Model, Relation_Model (Text, Context, After, Result.When_False, Initials => Initials,
              Catalog => Catalog, Policy => Policy)));
                  Read_Relation_Into (Text, Context, After, Result.When_False, Right, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
                  Lemma_Condition_Equality
                    (Right, Relation_Model (Text, Context, After, Result.When_False, Initials => Initials,
              Catalog => Catalog, Policy => Policy));
                  pragma Assert (Static => Same_Condition (Right, Right_Model));
               else
                  Read_Relation_Into (Text, Context, After, Incoming, Right, Initials,
              Catalog => Catalog, Policy => Policy);
                  Lemma_Condition_Equality
                    (Right, Right_Model);
                  pragma Assert (Static => Same_Condition (Right, Right_Model));
               end if;
               pragma Assert (Static => Right = Right_Model);
               pragma Assert (Static => Same_Condition (Right, Right_Model));
               pragma Assert (Static => Right = Relation_Model (Text, Context, After,
                 (if Selected = Short_And then Before.When_True
                    elsif Selected = Short_Or then Before.When_False else Incoming), Initials => Initials,
              Catalog => Catalog, Policy => Policy));
               if Right.After = 0 or else (Selected = Eager_Xor
                         and then not Xor_Free (Text, After, Right.After)) then
                  Result.After := 0;
                  Result.Reads := Scalar_Expressions.No_Reads;
                  Result.When_True.Path := Paths.Empty_Context;
                  Result.When_False := Result.When_True;
                  pragma Assert (Static => Result = Invalid_Condition (Before.When_True));
                  pragma Assert (Static => Tail = Invalid_Condition (Before.When_True));
                  pragma Assert (Static => Same_Condition (Result, Tail));
                  pragma Assert (Static =>
                    Result = Condition_Tail (Text, Context, Before, Operator, Chained, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy));
                  return;
               end if;
               declare
                  Reads : constant Scalar_Expressions.Read_Effect := Model_Union_Reads
                    (Catalog, Policy.Watch, Before.Reads, Right.Reads) with Ghost => Static;
                  Combined : constant Condition_Result (Active_Count) :=
                    (if Selected = Short_And then
                       (Active_Count, Right.After, Right.When_True, Joined (Before.When_False, Right.When_False), Reads)
                     elsif Selected = Short_Or then
                       (Active_Count, Right.After, Joined (Before.When_True, Right.When_True), Right.When_False, Reads)
                     else (Active_Count, Right.After, Incoming, Incoming, Reads))
                    with Ghost => Static;
               begin
                  --  Preserve logical identity of the aggregate's joined flows.
                  Lemma_Condition_Equality
                    (Combined,
                     (if Selected = Short_And then
                        (Active_Count, Right.After, Right.When_True, Joined (Before.When_False, Right.When_False), Reads)
                      elsif Selected = Short_Or then
                        (Active_Count, Right.After, Joined (Before.When_True, Right.When_True), Right.When_False, Reads)
                      else (Active_Count, Right.After, Incoming, Incoming, Reads)));
                  if Selected = Short_And then
                     pragma Assert (Static => Same_Flow (Result.When_False, Before.When_False));
                     pragma Assert (Static => Same_Flow (Combined.When_True, Right.When_True));
                     pragma Assert (Static => Same_Flow
                       (Combined.When_False, Joined (Before.When_False, Right.When_False)));
                     Lemma_Joined_Flow (Context, Result.When_False, Right.When_False);
                     pragma Assert (Static => Valid_Flow (Context, Combined.When_True));
                     pragma Assert (Static => Valid_Flow (Context, Combined.When_False));
                     Result.When_True := Right.When_True;
                     Lemma_Flow_Equality (Result.When_True, Right.When_True);
                     declare
                        Join_Input : constant Scalar_Flow (Active_Count) :=
                          Result.When_False with Ghost => Static;
                     begin
                        Lemma_Flow_Equality (Join_Input, Result.When_False);
                        pragma Assert (Static => Same_Flow (Join_Input, Before.When_False));
                        Join_Into (Result.When_False, Right.When_False);
                        Lemma_Join_Identity
                          (Result.When_False, Join_Input, Right.When_False);
                        pragma Assert (Static => Same_Flow
                          (Result.When_False, Joined (Before.When_False, Right.When_False)));
                     end;
                     pragma Assert (Static =>
                       Result.When_False = Joined (Before.When_False, Right.When_False));
                     Lemma_Flow_Equality
                       (Result.When_False, Joined (Before.When_False, Right.When_False));
                  elsif Selected = Short_Or then
                     pragma Assert (Static => Same_Flow (Result.When_True, Before.When_True));
                     pragma Assert (Static => Same_Flow
                       (Combined.When_True, Joined (Before.When_True, Right.When_True)));
                     pragma Assert (Static => Same_Flow (Combined.When_False, Right.When_False));
                     Lemma_Joined_Flow (Context, Result.When_True, Right.When_True);
                     pragma Assert (Static => Valid_Flow (Context, Combined.When_True));
                     pragma Assert (Static => Valid_Flow (Context, Combined.When_False));
                     declare
                        Join_Input : constant Scalar_Flow (Active_Count) :=
                          Result.When_True with Ghost => Static;
                     begin
                        Lemma_Flow_Equality (Join_Input, Result.When_True);
                        pragma Assert (Static => Same_Flow (Join_Input, Before.When_True));
                        Join_Into (Result.When_True, Right.When_True);
                        Lemma_Join_Identity
                          (Result.When_True, Join_Input, Right.When_True);
                        pragma Assert (Static => Same_Flow
                          (Result.When_True, Joined (Before.When_True, Right.When_True)));
                     end;
                     pragma Assert (Static =>
                       Result.When_True = Joined (Before.When_True, Right.When_True));
                     Lemma_Flow_Equality
                       (Result.When_True, Joined (Before.When_True, Right.When_True));
                     Result.When_False := Right.When_False;
                     Lemma_Flow_Equality (Result.When_False, Right.When_False);
                  else
                     Result.When_True := Incoming;
                     Result.When_False := Incoming;
                     Lemma_Flow_Equality (Result.When_True, Incoming);
                     Lemma_Flow_Equality (Result.When_False, Incoming);
                  end if;
                  pragma Assert (Static => Same_Flow (Result.When_True, Combined.When_True));
                  pragma Assert (Static => Same_Flow (Result.When_False, Combined.When_False));
                  Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Right.Reads);
                  pragma Assert (Static => Result.Reads = Reads);
                  Result.After := Right.After;
                  pragma Assert (Static => Result = Combined);
                  pragma Assert (Static => Same_Condition (Result, Combined));
                  pragma Assert (Static => Valid_Condition (Context, Result));
                  pragma Assert (Static => Result =
                    (if Selected = Short_And then
                       (Active_Count, Right.After, Right.When_True, Joined (Before.When_False, Right.When_False), Reads)
                     elsif Selected = Short_Or then
                       (Active_Count, Right.After, Joined (Before.When_True, Right.When_True), Right.When_False, Reads)
                     else (Active_Count, Right.After, Incoming, Incoming, Reads)));
                  pragma Assert (Static => Tail =
                    Condition_Tail (Text, Context, Combined, Selected, True, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy));
                  pragma Assert (Static => Same_Condition
                    (Tail, Condition_Tail (Text, Context, Result, Selected, True, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy)));
                  pragma Assert (Static =>
                    Condition_Tail (Text, Context, Before, Operator, Chained, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy) =
                      Condition_Tail (Text, Context, Result, Selected, True, Initials => Initials, Incoming => Incoming, Original_Start => Original_Start,
              Catalog => Catalog, Policy => Policy));
               end;
            end;
            Operator := Selected;
            Chained := True;
         end;
      end loop;
   end Read_Chain_Into;
   procedure Read_Condition_Into
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Result : out Condition_Result;
      Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;
      Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) is
      Initial_Result : constant Condition_Result (Facts.Count) :=
        Relation_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy) with Ghost => Static;
      --  The raw result before the final invalidation follows the same guarded
      --  tail call as the model; a failed relation keeps its initial record.
      Final_Result : constant Condition_Result (Facts.Count) :=
        (if Initial_Result.After = 0 then Initial_Result
         else Condition_Tail (Text, Context, Initial_Result, Short_And, False, Initials => Initials, Incoming => Facts, Original_Start => Position,
              Catalog => Catalog, Policy => Policy))
        with Ghost => Static;
      Expected : constant Condition_Result (Facts.Count) :=
        Condition_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy) with Ghost => Static;
   begin
      --  Isolate the model definition from the runtime result's later updates.
      pragma Assert (Static => Expected =
        (if Final_Result.After = 0 then Invalid_Condition (Facts) else Final_Result));
      Lemma_Condition_Equality
        (Expected,
         (if Final_Result.After = 0 then Invalid_Condition (Facts) else Final_Result));
      pragma Assert (Static => Same_Condition
        (Expected,
         (if Final_Result.After = 0 then Invalid_Condition (Facts) else Final_Result)));
      Read_Relation_Into (Text, Context, Position, Facts, Result, Initials => Initials,
              Catalog => Catalog, Policy => Policy);
      pragma Assert (Static => Result = Initial_Result);
      Lemma_Condition_Equality (Result, Initial_Result);
      pragma Assert (Static => Same_Condition (Result, Initial_Result));
      pragma Assert (Static => Valid_Flow (Context, Result.When_True));
      pragma Assert (Static => Valid_Flow (Context, Result.When_False));
      if Result.After /= 0 then
         declare
            Tail_Result : constant Condition_Result (Facts.Count) :=
              Condition_Tail (Text, Context, Initial_Result, Short_And, False, Initials => Initials, Incoming => Facts, Original_Start => Position,
              Catalog => Catalog, Policy => Policy)
              with Ghost => Static;
         begin
            Lemma_Condition_Equality
              (Tail_Result, Condition_Tail (Text, Context, Initial_Result, Short_And, False, Initials => Initials, Incoming => Facts, Original_Start => Position,
              Catalog => Catalog, Policy => Policy));
            --  Select Final_Result's nonzero branch before the buffer changes.
            pragma Assert (Static => Initial_Result.After /= 0);
            pragma Assert (Static => Final_Result = Tail_Result);
            Lemma_Condition_Equality (Final_Result, Tail_Result);
            if Chain_Token (Text, Result.After) /= No_Chain then
               Read_Chain_Into (Text, Context, Result, Initials => Initials, Incoming => Facts, Original_Start => Position,
              Catalog => Catalog, Policy => Policy);
               --  The exact chain post now transports across logical equality
               --  of its saved input and the already interpreted relation result.
               pragma Assert (Static =>
                 Result = Condition_Tail (Text, Context, Initial_Result, Short_And, False, Initials => Initials, Incoming => Facts, Original_Start => Position,
              Catalog => Catalog, Policy => Policy));
               pragma Assert (Static => Valid_Flow (Context, Result.When_True));
               pragma Assert (Static => Valid_Flow (Context, Result.When_False));
            else
               pragma Assert (Static =>
                 Condition_Tail (Text, Context, Initial_Result, Short_And, False, Initials => Initials, Incoming => Facts, Original_Start => Position,
              Catalog => Catalog, Policy => Policy) = Initial_Result);
               pragma Assert (Static => Valid_Flow (Context, Result.When_True));
               pragma Assert (Static => Valid_Flow (Context, Result.When_False));
            end if;
            pragma Assert (Static =>
              Result = Condition_Tail (Text, Context, Initial_Result, Short_And, False, Initials => Initials, Incoming => Facts, Original_Start => Position,
              Catalog => Catalog, Policy => Policy));
            Lemma_Condition_Equality
              (Result, Condition_Tail (Text, Context, Initial_Result, Short_And, False, Initials => Initials, Incoming => Facts, Original_Start => Position,
              Catalog => Catalog, Policy => Policy));
            pragma Assert (Static => Same_Condition (Result, Tail_Result));
            pragma Assert (Static => Result = Tail_Result);
            Lemma_Condition_Equality (Result, Tail_Result);
            pragma Assert (Static => Same_Condition (Result, Final_Result));
            pragma Assert (Static => Result = Final_Result);
         end;
      else
         pragma Assert (Static => Initial_Result.After = 0);
         pragma Assert (Static => Final_Result = Initial_Result);
         Lemma_Condition_Equality (Final_Result, Initial_Result);
         pragma Assert (Static => Same_Condition (Result, Initial_Result));
         pragma Assert (Static => Same_Condition (Result, Final_Result));
         pragma Assert (Static => Result = Final_Result);
      end if;
      pragma Assert (Static => Result = Final_Result);
      Lemma_Condition_Equality (Result, Final_Result);
      pragma Assert (Static => Same_Condition (Result, Final_Result));
      if Result.After = 0 then
         Invalidate_Condition (Facts, Result);
         Lemma_Condition_Equality (Result, Invalid_Condition (Facts));
         pragma Assert (Static => Same_Condition (Result, Invalid_Condition (Facts)));
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
      else
         pragma Assert (Static => Valid_Flow (Context, Result.When_True));
         pragma Assert (Static => Valid_Flow (Context, Result.When_False));
      end if;
      pragma Assert (Static => Same_Condition (Result, Expected));
      pragma Assert (Static => Result = Expected);
      pragma Assert (Static => Result = Condition_Model (Text, Context, Position, Facts, Initials => Initials,
              Catalog => Catalog, Policy => Policy));
   end Read_Condition_Into;

   function Boolean_Initializer_Model
     (Text : String; State : Parser_State; Position, Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Input_Result is
     (declare Context : constant Body_Context :=
        Initialization_Context (State, Mask_First, Mask_After);
              Value : constant Condition_Result := Condition_Model
                (Text, Context, Position, Initial_Flow (Context), State.Array_Names.Values, Catalog => Catalog);
      begin (Value.After, Value.Reads));

   function Boolean_Initializer
     (Text : String; State : Parser_State; Position, Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog)
      return Input_Result is
      Context : constant Body_Context :=
        Initialization_Context (State, Mask_First, Mask_After);
      Value : Condition_Result (State.Scalar_Names.Count);
   begin
      Read_Condition_Into
        (Text, Context, Position, Initial_Flow (Context), Value, State.Array_Names.Values, Catalog => Catalog);
      return (Value.After, Value.Reads);
   end Boolean_Initializer;

   function Boolean_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State is
      First : constant Literal_Position := Skip_At (Text, State.Position);
      After : constant Literal_Position := Name_After (Text, First);
      Colon_After : constant Literal_Position := Take_Token (Text, After, Colon);
      Constant_After : constant Literal_Position := Take_Token (Text, Colon_After, Constant_Keyword);
      Type_First : constant Literal_Position := Skip_At
        (Text, (if Constant_After /= 0 then Constant_After else Colon_After));
      Type_After : constant Literal_Position := Take_Token (Text, Type_First, Boolean_Name);
      Value_First : constant Literal_Position := Take_Token (Text, Type_After, Assignment);
      Context : Body_Context := Context_Of ((State, False, False));
      Value : Condition_Result (State.Scalar_Names.Count);
      Following : Literal_Position;
   begin
      if not New_Name_Allowed (Text, State, First, After, Arguments)
        or else Type_After = 0 or else Value_First = 0
        or else State.Boolean_Names.Count = Max_Boolean_Bindings
        or else Name_Is (Text, First, After, "boolean")
        or else Lookup_Name (Text, State.Names, Type_First, Type_After) /= 0
        or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, Type_First, Type_After) /= 0
        or else Array_Bindings.Lookup (Text, State.Array_Names.Names, Type_First, Type_After) /= 0
           or else Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, Type_First, Type_After) /= 0
        or else Lookup_Subtype (Text, State.Subtype_Names, Type_First, Type_After) /= 0
        or else Lookup_Boolean (Text, State.Boolean_Names, Type_First, Type_After) /= 0
           or else Functions.Lookup (Text, State.Functions, Type_First, Type_After) /= 0
           or else Procedures.Lookup (Text, State.Procedures, Type_First, Type_After) /= 0
           or else Formal_Hides (Text, State, Type_First, Type_After)
           or else (State.Hiding.Integer_Hidden and then Name_Is (Text, Type_First, Type_After, "integer"))
           or else (State.Hiding.Boolean_Hidden and then Name_Is (Text, Type_First, Type_After, "boolean"))
           or else (State.Hiding.Character_Hidden and then Name_Is (Text, Type_First, Type_After, "character"))
      then return Invalid_State; end if;
      Context.Scalar_Names := State.Scalar_Names;
      Context.Elaborating := True;
      Context.Mask_First := First;
      Context.Mask_After := After;
      Read_Condition_Into
        (Text, Context, Value_First, Initial_Flow (Context), Value, State.Array_Names.Values, Catalog => Catalog);
      Following := Take_Token (Text, Value.After, Semicolon);
      if Following <= State.Position then return Invalid_State; end if;
      return (State with delta Position => Following,
        Direct_Uses => Names.With_Validity_Query (State.Direct_Uses, Value.Reads.Queries_Validity),
        Direct_Callees => Packages.Union_Callees (State.Direct_Callees, Value.Reads.Direct_Callees),
        Boolean_Names =>
          (Count => State.Boolean_Names.Count + 1,
           Items => (State.Boolean_Names.Items with delta State.Boolean_Names.Count + 1 =>
             (First, After, Constant_After = 0, 0, 0, False, False))));
   end Boolean_Declaration_At;

   function Boolean_Target
     (Text : String; Context : Body_Context; Position : Literal_Position) return Boolean_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Position <= Text'Last + 1,
       Post => Boolean_Target'Result <= Context.Boolean_Names.Count;
   function Boolean_Target
     (Text : String; Context : Body_Context; Position : Literal_Position) return Boolean_Count is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
              After : constant Literal_Position := Name_After (Text, First);
      begin (if Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After) /= 0
        then 0 else Lookup_Boolean (Text, Context.Boolean_Names, First, After)));

   function Boolean_Assignment_Model
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Boolean_Assignment_Model'Result)
         and then (Boolean_Assignment_Model'Result.Position = 0
           or else Boolean_Assignment_Model'Result.Position > Scan.Position);
   function Boolean_Assignment_Model
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan is
     (declare First : constant Literal_Position := Skip_At (Text, Scan.Position);
              After : constant Literal_Position := Name_After (Text, First);
              Target : constant Boolean_Count := Boolean_Target (Text, Context, Scan.Position);
              Value : constant Condition_Result (Scan.Count) := Condition_Model
                (Text, Context, Take_Token (Text, After, Assignment), Scan.Facts, Catalog => Catalog);
      begin (if Target = 0 or else not Context.Boolean_Names.Items (Target).Mutable
        or else Value.After <= Scan.Position then Invalid_Body_Model (Scan)
        else (Scan with delta Position => Value.After, Assigned => True,
           Reads => Scalar_Expressions.Union_Reads (Scan.Reads, Value.Reads),
           Writes => Packages.Union (Scan.Writes, Binding_Read (Catalog, No_Watched_Object,
             (Context.Boolean_Names.Items (Target).First, Context.Boolean_Names.Items (Target).After),
             Functions.Boolean_Kind, False).State_Reads))));

   function Boolean_Assignment_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => (Runtime => Valid_Body (Text, Context, Boolean_Assignment_Body'Result)
         and then (Boolean_Assignment_Body'Result.Position = 0
           or else Boolean_Assignment_Body'Result.Position > Scan.Position),
         Static => Boolean_Assignment_Body'Result = Boolean_Assignment_Model (Text, Context, Scan, Catalog));
   function Boolean_Assignment_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan is
      First : constant Literal_Position := Skip_At (Text, Scan.Position);
      After : constant Literal_Position := Name_After (Text, First);
      Target : constant Boolean_Count := Boolean_Target (Text, Context, Scan.Position);
      Value : Condition_Result (Scan.Count);
   begin
      Read_Condition_Into (Text, Context, Take_Token (Text, After, Assignment), Scan.Facts, Value, Catalog => Catalog);
      if Target = 0 or else not Context.Boolean_Names.Items (Target).Mutable
        or else Value.After <= Scan.Position
      then return Invalid_Body (Scan); end if;
      return (Scan with delta Position => Value.After, Assigned => True,
           Reads => Scalar_Expressions.Union_Reads (Scan.Reads, Value.Reads),
           Writes => Packages.Union (Scan.Writes, Binding_Read (Catalog, No_Watched_Object,
             (Context.Boolean_Names.Items (Target).First, Context.Boolean_Names.Items (Target).After),
             Functions.Boolean_Kind, False).State_Reads));
   end Boolean_Assignment_Body;

   function Scalar_Target
     (Text : String; Context : Body_Context; Position : Literal_Position)
      return Scalar_Expressions.Binding_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Position <= Text'Last + 1,
       Post => Scalar_Target'Result <= Context.Scalar_Names.Count;
   function Scalar_Target
     (Text : String; Context : Body_Context; Position : Literal_Position)
      return Scalar_Expressions.Binding_Count is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
      After : constant Literal_Position := Name_After (Text, First);
      begin Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After));

   type String_Target_Result is record
      After : Literal_Position;
      Target : Binding_Count;
   end record;
   function Body_String_Target
     (Text : String; Context : Body_Context; Position : Literal_Position)
      return String_Target_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Position <= Text'Last + 1,
       Post => Body_String_Target'Result.Target <= Context.Names.Count
         and then (Body_String_Target'Result.After = 0
           or else Body_String_Target'Result.After in Position + 1 .. Text'Last + 1);
   function Body_String_Target
     (Text : String; Context : Body_Context; Position : Literal_Position)
      return String_Target_Result is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
      After : constant Literal_Position := Name_After (Text, First);
      Index : constant Binding_Count := Lookup_Name (Text, Context.Names, First, After);
      begin
        (if Index = 0
          or else Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After) /= 0
          or else not Context.Names.Items (Index).Mutable
         then (0, 0) else (After, Index)));

   function Scalar_Assignment_Model
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Scalar_Assignment_Model'Result)
         and then (Scalar_Assignment_Model'Result.Position = 0
           or else Scalar_Assignment_Model'Result.Position > Scan.Position);
   function Scalar_Assignment_Model
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan is
     (declare First : constant Literal_Position := Skip_At (Text, Scan.Position);
      After : constant Literal_Position := Name_After (Text, First);
      Target : constant Scalar_Expressions.Binding_Count :=
        Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After);
      Value : constant Scalar_Expressions.Expression_Result :=
        Read_Scalar_In_Flow
          (Text, Context, Take_Token (Text, After, Assignment), Scan.Facts, Catalog => Catalog);
      begin
        (if Target = 0 or else not Context.Scalar_Names.Items (Target).Mutable
           or else Value.After <= Scan.Position
           or else Scalars.Is_Empty (Value.Bounds)
           or else Value.Bounds.Lower < Context.Scalar_Names.Items (Target).Declared_Bounds.Lower
           or else Value.Bounds.Upper > Context.Scalar_Names.Items (Target).Declared_Bounds.Upper
         then Invalid_Body_Model (Scan)
         else (Scan with delta Position => Value.After, Assigned => True,
           Reads => Scalar_Expressions.Union_Reads (Scan.Reads, Value.Reads),
           Writes => Packages.Union (Scan.Writes, Binding_Read (Catalog, No_Watched_Object,
             (Context.Scalar_Names.Items (Target).First, Context.Scalar_Names.Items (Target).After),
             Functions.Integer_Kind, False).State_Reads),
           Facts => (Scan.Facts with delta Values => (Scan.Facts.Values with delta Target => Value.Bounds)))));

   function Scalar_Assignment_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => (Runtime => Valid_Body (Text, Context, Scalar_Assignment_Body'Result)
         and then (Scalar_Assignment_Body'Result.Position = 0
           or else Scalar_Assignment_Body'Result.Position > Scan.Position),
         Static => Scalar_Assignment_Body'Result = Scalar_Assignment_Model (Text, Context, Scan, Catalog));
   function Scalar_Assignment_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan is
      First : constant Literal_Position := Skip_At (Text, Scan.Position);
      After : constant Literal_Position := Name_After (Text, First);
      Target : constant Scalar_Expressions.Binding_Count :=
        Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After);
      Value : constant Scalar_Expressions.Expression_Result :=
        Read_Scalar_In_Flow (Text, Context, Take_Token (Text, After, Assignment), Scan.Facts, Catalog => Catalog);
   begin
      if Target = 0 or else not Context.Scalar_Names.Items (Target).Mutable
        or else Value.After <= Scan.Position or else Scalars.Is_Empty (Value.Bounds)
        or else Value.Bounds.Lower < Context.Scalar_Names.Items (Target).Declared_Bounds.Lower
        or else Value.Bounds.Upper > Context.Scalar_Names.Items (Target).Declared_Bounds.Upper
      then return Invalid_Body (Scan); end if;
      return Result : Body_Scan (Scan.Count) do
         Result := Scan;
         Result.Position := Value.After;
         Result.Assigned := True;
         Result.Reads := Scalar_Expressions.Union_Reads (Scan.Reads, Value.Reads);
         Result.Writes := Packages.Union (Scan.Writes, Binding_Read (Catalog, No_Watched_Object,
             (Context.Scalar_Names.Items (Target).First, Context.Scalar_Names.Items (Target).After),
             Functions.Integer_Kind, False).State_Reads);
         Result.Facts.Values (Target) := Value.Bounds;
      end return;
   end Scalar_Assignment_Body;

   function Array_Target
     (Text : String; Context : Body_Context; Position : Literal_Position)
      return Array_Bindings.Binding_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Position <= Text'Last + 1,
       Post => Array_Target'Result <= Context.Array_Names.Count;
   function Array_Target
     (Text : String; Context : Body_Context; Position : Literal_Position)
      return Array_Bindings.Binding_Count is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
              After : constant Literal_Position := Name_After (Text, First);
      begin (if Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After) /= 0
             then 0 else Array_Bindings.Lookup (Text, Context.Array_Names, First, After)));

   function Array_Assignment_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Array_Assignment_Body'Result)
         and then (Array_Assignment_Body'Result.Position = 0
           or else Array_Assignment_Body'Result.Position > Scan.Position);
   function Array_Assignment_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan is
      First : constant Literal_Position := Skip_At (Text, Scan.Position);
      After : constant Literal_Position := Name_After (Text, First);
      Target : constant Array_Bindings.Binding_Count := Array_Target (Text, Context, Scan.Position);
      Subscript, Value : Scalar_Expressions.Expression_Result;
   begin
      if Target = 0 or else not Context.Array_Names.Items (Target).Mutable
        or else Context.Array_Names.Items (Target).Boolean_Elements
      then return Invalid_Body (Scan); end if;
      Subscript := Read_Scalar_In_Flow (Text, Context,
        Take_Token (Text, After, Left_Parenthesis), Scan.Facts,
        Array_Reads => Scalar_Expressions.No_Elements, Catalog => Catalog);
      if Subscript.After = 0 or else Subscript.Operands = Scalar_Expressions.Max_Operands
        or else not Array_Bindings.Contains (Context.Array_Names.Items (Target), Subscript.Bounds)
      then return Invalid_Body (Scan); end if;
      Value := Read_Scalar_In_Flow (Text, Context,
        Take_Token (Text, Take_Token (Text, Subscript.After, Right_Parenthesis), Assignment),
        Scan.Facts, Catalog => Catalog);
      if Value.After <= Scan.Position or else Scalars.Is_Empty (Value.Bounds)
        or else Value.Bounds.Lower < Context.Array_Names.Items (Target).Component_Bounds.Lower
        or else Value.Bounds.Upper > Context.Array_Names.Items (Target).Component_Bounds.Upper
      then return Invalid_Body (Scan); end if;
      return (Scan with delta Position => Value.After, Assigned => True,
        Reads => Scalar_Expressions.Union_Reads (Scan.Reads, Scalar_Expressions.Union_Reads (Subscript.Reads, Value.Reads)));
   end Array_Assignment_Body;

   function Boolean_Array_Assignment_Model
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Boolean_Array_Assignment_Model'Result)
         and then (Boolean_Array_Assignment_Model'Result.Position = 0
           or else Boolean_Array_Assignment_Model'Result.Position > Scan.Position);
   function Boolean_Array_Assignment_Model
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan is
     (declare Target : constant Array_Bindings.Binding_Count := Array_Target (Text, Context, Scan.Position);
              Component : constant Input_Result := Boolean_Target_Component (Text, Context, Scan.Position, Scan.Facts, Catalog);
              Value : constant Condition_Result (Scan.Count) := Condition_Model
                (Text, Context, Take_Token (Text, Component.After, Assignment), Scan.Facts, Catalog => Catalog);
      begin
        (if Target = 0 or else not Context.Array_Names.Items (Target).Boolean_Elements
           or else not Context.Array_Names.Items (Target).Mutable or else Component.After = 0
           or else Value.After <= Scan.Position then Invalid_Body_Model (Scan)
         else (Scan with delta Position => Value.After, Assigned => True,
           Reads => Scalar_Expressions.Union_Reads (Scan.Reads, Scalar_Expressions.Union_Reads (Component.Reads, Value.Reads)))));

   function Boolean_Array_Assignment_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => (Runtime => Valid_Body (Text, Context, Boolean_Array_Assignment_Body'Result)
         and then (Boolean_Array_Assignment_Body'Result.Position = 0
           or else Boolean_Array_Assignment_Body'Result.Position > Scan.Position),
         Static => Boolean_Array_Assignment_Body'Result = Boolean_Array_Assignment_Model (Text, Context, Scan, Catalog));
   function Boolean_Array_Assignment_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan is
      Target : constant Array_Bindings.Binding_Count := Array_Target (Text, Context, Scan.Position);
      Component : constant Input_Result := Boolean_Target_Component (Text, Context, Scan.Position, Scan.Facts, Catalog);
      Value : Condition_Result (Scan.Count);
   begin
      Read_Condition_Into
        (Text, Context, Take_Token (Text, Component.After, Assignment), Scan.Facts, Value, Catalog => Catalog);
      if Target = 0 or else not Context.Array_Names.Items (Target).Boolean_Elements
        or else not Context.Array_Names.Items (Target).Mutable or else Component.After = 0
        or else Value.After <= Scan.Position then return Invalid_Body (Scan); end if;
      return (Scan with delta Position => Value.After, Assigned => True,
           Reads => Scalar_Expressions.Union_Reads (Scan.Reads, Scalar_Expressions.Union_Reads (Component.Reads, Value.Reads)));
   end Boolean_Array_Assignment_Body;

   function Array_Actual_After
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Type_Id : Array_Bindings.Type_Count) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context),
       Post => Array_Actual_After'Result = 0
         or else Array_Actual_After'Result in Position + 1 .. Text'Last + 1;
   function Array_Actual_After
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Type_Id : Array_Bindings.Type_Count) return Literal_Position is
     (declare First : constant Literal_Position := Skip_At (Text, Position);
       After : constant Literal_Position := Name_After (Text, First);
       Target : constant Array_Bindings.Binding_Count := Array_Target (Text, Context, Position);
      begin (if Type_Id = 0 or else Target = 0
        or else Context.Array_Names.Items (Target).Type_Id /= Type_Id
       then 0 else After));

   type Actual_Association is record
      Formal : Functions.Formal_Count;
      Payload_First : Literal_Position;
      Named : Boolean;
   end record;
   Invalid_Association : constant Actual_Association := (0, 0, False);

   function Function_Formal_Model
     (Text : String; Catalog : Functions.Metadata; First, Last : Functions.Formal_Index;
      Name_First, Name_After : Literal_Position) return Functions.Formal_Count
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Functions.Valid_Metadata (Text, Catalog)
         and then First <= Last and then Last <= Catalog.Parameter_Count
         and then Name_First <= Text'Last + 1 and then Name_After <= Text'Last + 1,
       Post => Function_Formal_Model'Result = 0
         or else Function_Formal_Model'Result in First .. Last,
       Subprogram_Variant => (Decreases => Last - First);
   function Function_Formal_Model
     (Text : String; Catalog : Functions.Metadata; First, Last : Functions.Formal_Index;
      Name_First, Name_After : Literal_Position) return Functions.Formal_Count is
     (if Name_First = 0 or else Name_After <= Name_First then 0
      elsif Equal_Name (Text, Catalog.Parameters (First).First,
                        Catalog.Parameters (First).After, Name_First, Name_After)
      then First
      elsif First = Last then 0
      else Function_Formal_Model (Text, Catalog, First + 1, Last, Name_First, Name_After));
   function Function_Formal_At
     (Text : String; Catalog : Functions.Metadata; First, Last : Functions.Formal_Index;
      Name_First, Name_After : Literal_Position) return Functions.Formal_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Functions.Valid_Metadata (Text, Catalog)
         and then First <= Last and then Last <= Catalog.Parameter_Count
         and then Name_First <= Text'Last + 1 and then Name_After <= Text'Last + 1,
       Post => (Runtime => Function_Formal_At'Result = 0
         or else Function_Formal_At'Result in First .. Last,
         Static => Function_Formal_At'Result =
           Function_Formal_Model (Text, Catalog, First, Last, Name_First, Name_After));
   function Function_Formal_At
     (Text : String; Catalog : Functions.Metadata; First, Last : Functions.Formal_Index;
      Name_First, Name_After : Literal_Position) return Functions.Formal_Count is
      Index : Functions.Formal_Index := First;
   begin
      if Name_First = 0 or else Name_After <= Name_First then return 0; end if;
      loop
         pragma Loop_Invariant (Index in First .. Last);
         pragma Loop_Invariant (Static =>
           Function_Formal_Model (Text, Catalog, First, Last, Name_First, Name_After) =
             Function_Formal_Model (Text, Catalog, Index, Last, Name_First, Name_After));
         pragma Loop_Variant (Increases => Index);
         if Equal_Name (Text, Catalog.Parameters (Index).First,
                        Catalog.Parameters (Index).After, Name_First, Name_After)
         then return Index; end if;
         if Index = Last then return 0; end if;
         Index := Index + 1;
      end loop;
   end Function_Formal_At;

   function Procedure_Formal_Model
     (Text : String; Catalog : Procedures.Metadata; First, Last : Procedures.Formal_Index;
      Name_First, Name_After : Literal_Position) return Procedures.Formal_Count
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Procedures.Valid_Metadata (Text, Catalog)
         and then First <= Last and then Last <= Catalog.Parameter_Count
         and then Name_First <= Text'Last + 1 and then Name_After <= Text'Last + 1,
       Post => Procedure_Formal_Model'Result = 0
         or else Procedure_Formal_Model'Result in First .. Last,
       Subprogram_Variant => (Decreases => Last - First);
   function Procedure_Formal_Model
     (Text : String; Catalog : Procedures.Metadata; First, Last : Procedures.Formal_Index;
      Name_First, Name_After : Literal_Position) return Procedures.Formal_Count is
     (if Name_First = 0 or else Name_After <= Name_First then 0
      elsif Equal_Name (Text, Catalog.Parameters (First).First,
                        Catalog.Parameters (First).After, Name_First, Name_After)
      then First
      elsif First = Last then 0
      else Procedure_Formal_Model (Text, Catalog, First + 1, Last, Name_First, Name_After));
   function Procedure_Formal_At
     (Text : String; Catalog : Procedures.Metadata; First, Last : Procedures.Formal_Index;
      Name_First, Name_After : Literal_Position) return Procedures.Formal_Count
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Procedures.Valid_Metadata (Text, Catalog)
         and then First <= Last and then Last <= Catalog.Parameter_Count
         and then Name_First <= Text'Last + 1 and then Name_After <= Text'Last + 1,
       Post => (Runtime => Procedure_Formal_At'Result = 0
         or else Procedure_Formal_At'Result in First .. Last,
         Static => Procedure_Formal_At'Result =
           Procedure_Formal_Model (Text, Catalog, First, Last, Name_First, Name_After));
   function Procedure_Formal_At
     (Text : String; Catalog : Procedures.Metadata; First, Last : Procedures.Formal_Index;
      Name_First, Name_After : Literal_Position) return Procedures.Formal_Count is
      Index : Procedures.Formal_Index := First;
   begin
      if Name_First = 0 or else Name_After <= Name_First then return 0; end if;
      loop
         pragma Loop_Invariant (Index in First .. Last);
         pragma Loop_Invariant (Static =>
           Procedure_Formal_Model (Text, Catalog, First, Last, Name_First, Name_After) =
             Procedure_Formal_Model (Text, Catalog, Index, Last, Name_First, Name_After));
         pragma Loop_Variant (Increases => Index);
         if Equal_Name (Text, Catalog.Parameters (Index).First,
                        Catalog.Parameters (Index).After, Name_First, Name_After)
         then return Index; end if;
         if Index = Last then return 0; end if;
         Index := Index + 1;
      end loop;
   end Procedure_Formal_At;

   function Function_Association
     (Text : String; Position : Literal_Position; Catalog : Functions.Metadata;
      First, Last, Ordinal : Functions.Formal_Index; Named : Boolean) return Actual_Association
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Functions.Valid_Metadata (Text, Catalog)
         and then First <= Ordinal and then Ordinal <= Last and then Last <= Catalog.Parameter_Count,
       Post => Function_Association'Result.Payload_First <= Text'Last + 1
         and then (Function_Association'Result.Formal = 0
           or else (Function_Association'Result.Formal in First .. Last
             and then Function_Association'Result.Payload_First >= Position));
   function Function_Association
     (Text : String; Position : Literal_Position; Catalog : Functions.Metadata;
      First, Last, Ordinal : Functions.Formal_Index; Named : Boolean) return Actual_Association is
     (declare Name_First : constant Literal_Position := Skip_At (Text, Position);
              Name_End : constant Literal_Position := Name_After (Text, Name_First);
              Payload : constant Literal_Position := Take_Token (Text, Name_End, Arrow);
      begin (if Position = 0 then Invalid_Association
       elsif Payload /= 0 then
         (Function_Formal_At (Text, Catalog, First, Last, Name_First, Name_End), Payload, True)
       elsif Named then Invalid_Association
       else (Ordinal, Position, False)));

   --  Select a formal by its declaration spelling; the surrounding operand
   --  reader checks object visibility only in the resulting payload.
   function Package_Association
     (Text : String; Position : Literal_Position; Info : Packages.Metadata;
      First, Last, Ordinal : Packages.Formal_Index; Named : Boolean) return Actual_Association
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then First <= Ordinal
         and then Ordinal <= Last and then Last <= Info.Parameter_Count,
       Post => Package_Association'Result.Payload_First <= Text'Last + 1
         and then (Package_Association'Result.Formal = 0
           or else (Package_Association'Result.Formal in First .. Last
             and then Package_Association'Result.Payload_First >= Position));
   function Package_Association
     (Text : String; Position : Literal_Position; Info : Packages.Metadata;
      First, Last, Ordinal : Packages.Formal_Index; Named : Boolean) return Actual_Association is
      Start : constant Literal_Position := Skip_At (Text, Position);
      After : constant Literal_Position := Name_After (Text, Start);
      Payload : constant Literal_Position := Take_Token (Text, After, Arrow);
   begin
      if Position = 0 then return Invalid_Association;
      elsif Payload = 0 then return (if Named then Invalid_Association else (Ordinal, Position, False));
      end if;
      --  Match the package association fold, which selects the last matching slot.
      for Slot in reverse First .. Last loop
         if Packages.Same_Name (Text, Info.Parameters (Slot).Spec_Name, (Start, After)) then
            return (Slot, Payload, True);
         end if;
      end loop;
      return Invalid_Association;
   end Package_Association;

   function Input_Association
     (Text : String; Position : Literal_Position; Catalog : Function_Catalog; Head : Function_Head;
      First, Last, Ordinal : Functions.Formal_Index; Named : Boolean) return Actual_Association
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Function_Head (Catalog, Head)
         and then First <= Ordinal and then Ordinal <= Last and then Last <= Input_Limit (Catalog, Head),
       Post => Input_Association'Result.Payload_First <= Text'Last + 1
         and then (Input_Association'Result.Formal = 0
           or else (Input_Association'Result.Formal in First .. Last
             and then Input_Association'Result.Payload_First >= Position));
   function Input_Association
     (Text : String; Position : Literal_Position; Catalog : Function_Catalog; Head : Function_Head;
      First, Last, Ordinal : Functions.Formal_Index; Named : Boolean) return Actual_Association is
     (if Head.Origin = Local_Function then
        Function_Association (Text, Position, Catalog.Locals, First, Last, Ordinal, Named)
      else Package_Association (Text, Position, Catalog.Library_Info, First, Last, Ordinal, Named));

   function Read_Function_Input
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Parameter : Functions.Formal; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array) return Input_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After),
       Post => (Runtime => (if Read_Function_Input'Result.After = 0 then Read_Function_Input'Result = Invalid_Input
         else Read_Function_Input'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Read_Function_Input'Result.After, Read_Function_Input'Result.Reads)),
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
       Post => (Runtime => (if Read_Input_Step'Result.After = 0 then Read_Input_Step'Result = Invalid_Input_Step
         else Read_Input_Step'Result.After in Position + 1 .. Text'Last + 1
           and then Read_Input_Step'Result.Selected in First .. Last
           and then not Seen (Read_Input_Step'Result.Selected)),
         Static => Valid_Result_Reads (Catalog, Policy.Watch, Read_Input_Step'Result.After, Read_Input_Step'Result.Reads)),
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
   --  The loop and the recursive model use this same logical array update.
   function Mark_Input (Seen : Function_Input_Set; Slot : Functions.Formal_Index) return Function_Input_Set
     with Global => null,
       Post => (for all I in Functions.Formal_Index =>
         Mark_Input'Result (I) = (if I = Slot then True else Seen (I)));
   function Mark_Input (Seen : Function_Input_Set; Slot : Functions.Formal_Index) return Function_Input_Set is
     (Seen with delta Slot => True);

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
       Post => (Runtime => (if Input_Tail_Model'Result.After = 0 then Input_Tail_Model'Result = Invalid_Input
         else Input_Tail_Model'Result.After in Position + 1 .. Text'Last + 1),
         Static => (if Valid_Read_Effect (Catalog, Policy.Watch, Reads) then
           Valid_Result_Reads (Catalog, Policy.Watch, Input_Tail_Model'Result.After, Input_Tail_Model'Result.Reads))),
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
            Step.Named, Mark_Input (Seen, Step.Selected), Combined)))));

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
            First, Last, First, False, No_Function_Inputs, Scalar_Expressions.No_Reads)
           and then Valid_Result_Reads (Catalog, Policy.Watch, Read_Many_Inputs'Result.After, Read_Many_Inputs'Result.Reads)),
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
            declare
               Combined : constant Scalar_Expressions.Read_Effect :=
                 Scalar_Expressions.Union_Reads (Reads, Step.Reads);
            begin
               if Ordinal = Last then
                  pragma Assert (Static => Tail = (Step.After, Combined));
                  return (Step.After, Combined);
               end if;
               declare
                  Updated : constant Function_Input_Set := Mark_Input (Seen, Step.Selected);
                  Next : constant Input_Result := Input_Tail_Model
                    (Text, Context, Step.After, Facts, Catalog, Head, Policy, Initials,
                     First, Last, Ordinal + 1, Step.Named, Updated, Combined) with Ghost => Static;
               begin
                  pragma Assert (Static => Tail = Next);
                  Seen := Updated;
                  Reads := Combined;
                  Named := Step.Named;
                  Cursor := Step.After;
               end;
            end;
         end;
      end loop;
      return Invalid_Input;
   end Read_Many_Inputs;

   function Call_Value
     (Catalog : Function_Catalog; Head : Function_Head; Watch : Watched_Object;
      Input : Input_Result)
      return Scalar_Expressions.Expression_Result is
     (if Input.After = 0 then Scalar_Expressions.Invalid else
       (Input.After, Function_Signature (Catalog, Head).Result_Bounds, 1, False,
        (if Head.Origin = Library_Function then Scalar_Expressions.Union_Reads
           (Input.Reads, Scalar_Expressions.Callee_Reads (Catalog.Library_Info, Watch, Head.Library_Id))
         else Input.Reads)))
     with Global => null, Pre => Valid_Function_Head (Catalog, Head),
       Post => (Static => (if Input.After = 0 then Call_Value'Result = Scalar_Expressions.Invalid
         else Call_Value'Result.After = Input.After and then Call_Value'Result.Operands = 1
           and then not Call_Value'Result.Static
           and then Call_Value'Result.Bounds = Function_Signature (Catalog, Head).Result_Bounds
           and then (if Valid_Read_Effect (Catalog, Watch, Input.Reads)
             and then (Head.Origin /= Library_Function or else Packages.Within
               (Catalog.Library_Info.Routines (Head.Library_Id).May_Read, Catalog.Library_Info.State_Count))
             then Valid_Read_Effect (Catalog, Watch, Call_Value'Result.Reads))));

   function Read_User_Call
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Expected_Kind : Functions.Scalar_Kind; Policy : Input_Policy;
      Initials : Array_Bindings.Element_Array; Protected_Getter : Boolean := False)
      return Scalar_Expressions.Expression_Result is
      Head : constant Function_Head := Call_Function_Head (Text, Context, Catalog, Position, Policy.Mask, Protected_Getter);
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
              Call_Value (Catalog, Head, Policy.Watch, (Head.After, Scalar_Expressions.No_Reads)));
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
            begin return Call_Value (Catalog, Head, Policy.Watch, (Step.After, Step.Reads)); end;
         end if;
         return Call_Value (Catalog, Head, Policy.Watch, Read_Many_Inputs
           (Text, Context, Start, Facts, Catalog, Head, Policy, Initials, Item.Formal_First, Last));
      end;
   end Read_User_Call;

   function Procedure_Association
     (Text : String; Position : Literal_Position; Catalog : Procedures.Metadata;
      First, Last, Ordinal : Procedures.Formal_Index; Named : Boolean) return Actual_Association
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Procedures.Valid_Metadata (Text, Catalog)
         and then First <= Ordinal and then Ordinal <= Last and then Last <= Catalog.Parameter_Count,
       Post => Procedure_Association'Result.Payload_First <= Text'Last + 1
         and then (Procedure_Association'Result.Formal = 0
           or else (Procedure_Association'Result.Formal in First .. Last
             and then Procedure_Association'Result.Payload_First >= Position));
   function Procedure_Association
     (Text : String; Position : Literal_Position; Catalog : Procedures.Metadata;
      First, Last, Ordinal : Procedures.Formal_Index; Named : Boolean) return Actual_Association is
     (declare Name_First : constant Literal_Position := Skip_At (Text, Position);
              Name_End : constant Literal_Position := Name_After (Text, Name_First);
              Payload : constant Literal_Position := Take_Token (Text, Name_End, Arrow);
      begin (if Position = 0 then Invalid_Association
       elsif Payload /= 0 then
         (Procedure_Formal_At (Text, Catalog, First, Last, Name_First, Name_End), Payload, True)
       elsif Named then Invalid_Association
       else (Ordinal, Position, False)));

   type Procedure_Actual_Result is record
      First, After : Literal_Position;
      Scalar : Scalar_Expressions.Binding_Count;
      Flag : Boolean_Count;
   end record;
   Invalid_Procedure_Actual : constant Procedure_Actual_Result := (0, 0, 0, 0);
   function Procedure_Target_Actual
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Parameter : Procedures.Formal) return Procedure_Actual_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts),
       Post => Procedure_Target_Actual'Result.Scalar <= Context.Scalar_Names.Count
         and then Procedure_Target_Actual'Result.Flag <= Context.Boolean_Names.Count
         and then (if Procedure_Target_Actual'Result.After /= 0
           and then Procedure_Target_Actual'Result.Scalar /= 0 then
             Context.Scalar_Names.Items (Procedure_Target_Actual'Result.Scalar).Mutable
             and then not Scalars.Is_Empty (Parameter.Bounds)
             and then Included (Parameter.Bounds,
               Context.Scalar_Names.Items (Procedure_Target_Actual'Result.Scalar).Declared_Bounds))
         and then (Procedure_Target_Actual'Result.After = 0
           or else (Procedure_Target_Actual'Result.First >= Position
             and then Procedure_Target_Actual'Result.First > 0
             and then Procedure_Target_Actual'Result.After in
               Procedure_Target_Actual'Result.First + 1 .. Text'Last + 1));
   function Procedure_Target_Actual
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Facts : Scalar_Flow; Parameter : Procedures.Formal) return Procedure_Actual_Result is
      First : constant Literal_Position := Skip_At (Text, Position);
      After : constant Literal_Position := Name_After (Text, First);
      Scalar : constant Scalar_Expressions.Binding_Count := Scalar_Target (Text, Context, Position);
      Flag : constant Boolean_Count := Boolean_Target (Text, Context, Position);
   begin
      if First = 0 or else After <= First or else Parameter.Type_Id /= 0 then return Invalid_Procedure_Actual; end if;
      if Parameter.Kind = Functions.Integer_Kind then
         if Scalar = 0 or else not Context.Scalar_Names.Items (Scalar).Mutable
           or else Scalars.Is_Empty (Parameter.Bounds)
           or else not Included (Parameter.Bounds, Context.Scalar_Names.Items (Scalar).Declared_Bounds)
           or else (Parameter.Mode = Procedures.Input_Output
             and then (Scalars.Is_Empty (Facts.Values (Scalar))
               or else not Included (Facts.Values (Scalar), Parameter.Bounds)))
         then return Invalid_Procedure_Actual; end if;
         return (First, After, Scalar, 0);
      else
         if Flag = 0 or else not Context.Boolean_Names.Items (Flag).Mutable
         then return Invalid_Procedure_Actual; end if;
         return (First, After, 0, Flag);
      end if;
   end Procedure_Target_Actual;
   function Visible_State
     (Text : String; Context : Body_Context; Info : Packages.Metadata;
      Index : Packages.State_Index) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context),
       Post => (if Visible_State'Result then
         Index <= Info.State_Count and then Packages.Valid_Name (Text, Info.States (Index).Name))
   is
      Name : constant Packages.Name_Span := Info.States (Index).Name;
      Scalar : Scalar_Expressions.Binding_Count;
      Flag : Boolean_Count;
   begin
      if Index > Info.State_Count or else not Packages.Valid_Name (Text, Name) then return False; end if;
      Scalar := Scalar_Expressions.Lookup (Text, Context.Scalar_Names, Name.First, Name.After);
      if Info.States (Index).Kind = Functions.Integer_Kind then
         return Scalar /= 0 and then Context.Scalar_Names.Items (Scalar).First = Name.First
           and then Context.Scalar_Names.Items (Scalar).After = Name.After;
      end if;
      if Scalar /= 0 then return False; end if;
      Flag := Lookup_Boolean (Text, Context.Boolean_Names, Name.First, Name.After);
      return Flag /= 0 and then Context.Boolean_Names.Items (Flag).First = Name.First
        and then Context.Boolean_Names.Items (Flag).After = Name.After;
   end Visible_State;

   type Procedure_Origin is (No_Procedure, Local_Procedure, Library_Procedure);
   type Procedure_Head (Origin : Procedure_Origin := No_Procedure) is record
      After : Literal_Position;
      case Origin is
         when No_Procedure => null;
         when Local_Procedure => Local_Id : Procedures.Procedure_Index;
         when Library_Procedure => Library_Id : Packages.Routine_Index;
      end case;
   end record;
   No_Procedure_Head : constant Procedure_Head := (No_Procedure, 0);

   function Valid_Procedure_Head
     (Catalog : Function_Catalog; Locals : Procedures.Metadata; Head : Procedure_Head) return Boolean is
     (case Head.Origin is
        when Local_Procedure => Catalog.Role in Main_Unit | Closed_Local and then Head.Local_Id <= Locals.Count,
        when Library_Procedure => Catalog.Role in Main_Unit | Package_Routine
          and then Head.Library_Id <= Catalog.Library_Info.Completed
          and then Catalog.Library_Info.Routines (Head.Library_Id).Kind = Packages.Procedure_Routine,
        when No_Procedure => False);

   function Resolve_Procedure
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Locals : Procedures.Metadata; Position : Literal_Position) return Procedure_Head
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Function_Catalog (Text, Catalog) and then Procedures.Valid_Metadata (Text, Locals),
       Post => (if Resolve_Procedure'Result.Origin = No_Procedure then Resolve_Procedure'Result.After = 0
         else Resolve_Procedure'Result.After in Position + 1 .. Text'Last + 1
           and then Valid_Procedure_Head (Catalog, Locals, Resolve_Procedure'Result));
   function Resolve_Procedure
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Locals : Procedures.Metadata; Position : Literal_Position) return Procedure_Head is
      Ref : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, Position);
      Name : constant Packages.Name_Span := (Ref.First, Ref.After);
      Qualifier : constant Packages.Name_Span := (Ref.Qualifier_First, Ref.Qualifier_After);
      Local : Procedures.Procedure_Count;
      Library : Packages.Routine_Count_Type;
      Protected_Op : Protected_Reference;
   begin
      if Ref.After = 0 or else Catalog.Role in No_User_Calls | Protected_Action then return No_Procedure_Head; end if;
      Protected_Op := Protected_Operation_At (Text, Context, Catalog, Position, Packages.Procedure_Routine);
      if Protected_Op.Id /= 0 then return (Library_Procedure, Protected_Op.After, Protected_Op.Id); end if;
      if Ref.Qualifier_First = 0 then
         if Head_Hidden (Text, Context, Catalog, Name, Packages.No_Name) then return No_Procedure_Head; end if;
         if Catalog.Role in Main_Unit | Closed_Local then
            Local := Procedures.Lookup (Text, Locals, Name.First, Name.After);
            return (if Local = 0 then No_Procedure_Head else (Local_Procedure, Ref.After, Local));
         end if;
      elsif Catalog.Role /= Main_Unit or else not Packages.Same_Name
        (Text, Qualifier, (Catalog.Library_Info.Name_First, Catalog.Library_Info.Name_After))
        or else Head_Hidden (Text, Context, Catalog, Qualifier, Packages.No_Name)
      then return No_Procedure_Head;
      end if;
      Library := Packages.Lookup_Routine (Text, Catalog.Library_Info, Name);
      if Library = 0 or else Library <= Catalog.Library_Info.Protected_Routine_Count
        or else Catalog.Library_Info.Routines (Library).Kind /= Packages.Procedure_Routine
      then return No_Procedure_Head; end if;
      return (Library_Procedure, Ref.After, Library);
   end Resolve_Procedure;

   function Procedure_Signature
     (Catalog : Function_Catalog; Locals : Procedures.Metadata; Head : Procedure_Head) return Procedures.Signature is
     (case Head.Origin is
        when No_Procedure => Procedures.Empty_Signature,
        when Local_Procedure => Locals.Items (Head.Local_Id),
        when Library_Procedure =>
          (declare Item : constant Packages.Routine := Catalog.Library_Info.Routines (Head.Library_Id);
           begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Formal_First, Item.Count, Item.Effects)))
     with Global => null, Pre => Valid_Procedure_Head (Catalog, Locals, Head);

   function Procedure_Formal_Limit
     (Catalog : Function_Catalog; Locals : Procedures.Metadata; Head : Procedure_Head) return Procedures.Formal_Count is
     (if Head.Origin = Local_Procedure then Locals.Parameter_Count else Catalog.Library_Info.Parameter_Count)
     with Global => null, Pre => Valid_Procedure_Head (Catalog, Locals, Head);

   function Procedure_Formal
     (Catalog : Function_Catalog; Locals : Procedures.Metadata; Head : Procedure_Head;
      Slot : Procedures.Formal_Index) return Procedures.Formal is
     (if Head.Origin = Local_Procedure then Locals.Parameters (Slot) else
       (declare Item : constant Packages.Formal := Catalog.Library_Info.Parameters (Slot);
        begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Kind, Item.Bounds, 0, Item.Mode)))
     with Global => null, Pre => Valid_Procedure_Head (Catalog, Locals, Head)
       and then Slot <= Procedure_Formal_Limit (Catalog, Locals, Head);

   function Input_Formal (Item : Procedures.Formal) return Functions.Formal is
     ((Item.First, Item.After, Item.Kind, Item.Bounds, Item.Type_Id));

   function Writable_Identity (Context : Body_Context; Actual : Procedure_Actual_Result) return Watched_Object is
     (if Actual.After = 0 then No_Watched_Object
      elsif Actual.Scalar /= 0 then
        (True, (Context.Scalar_Names.Items (Actual.Scalar).First, Context.Scalar_Names.Items (Actual.Scalar).After),
         Functions.Integer_Kind)
      elsif Actual.Flag /= 0 then
        (True, (Context.Boolean_Names.Items (Actual.Flag).First, Context.Boolean_Names.Items (Actual.Flag).After),
         Functions.Boolean_Kind)
      else No_Watched_Object)
     with Global => null,
       Pre => Actual.Scalar <= Context.Scalar_Names.Count and then Actual.Flag <= Context.Boolean_Names.Count;

   type Checked_Actual is record
      First, After : Literal_Position := 0;
      Target : Procedure_Actual_Result := Invalid_Procedure_Actual;
      Object : Watched_Object := No_Watched_Object;
      State : Packages.State_Id := 0;
      Reads : Scalar_Expressions.Read_Effect := Scalar_Expressions.No_Reads;
   end record;
   type Checked_Actuals is array (Procedures.Formal_Index range <>) of Checked_Actual;

   function Procedure_Payload
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Parameter : Procedures.Formal) return Checked_Actual
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog),
       Post => (Procedure_Payload'Result.After = 0 or else
          (Procedure_Payload'Result.First = Position and then Procedure_Payload'Result.After in Position + 1 .. Text'Last + 1
           and then Procedure_Payload'Result.Object.Present = (Parameter.Mode /= Procedures.Input)))
         and then Procedure_Payload'Result.Target.Scalar <= Context.Scalar_Names.Count
         and then Procedure_Payload'Result.Target.Flag <= Context.Boolean_Names.Count
         and then Procedure_Payload'Result.State <= Catalog.Library_Info.State_Count
         and then Packages.Within (Procedure_Payload'Result.Reads.State_Reads, Catalog.Library_Info.State_Count);
   function Procedure_Payload
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Catalog : Function_Catalog; Parameter : Procedures.Formal) return Checked_Actual is
      Target : Procedure_Actual_Result;
      Object : Watched_Object;
      State : Packages.State_Id := 0;
      Reads : Scalar_Expressions.Read_Effect := Scalar_Expressions.No_Reads;
   begin
      if Parameter.Mode = Procedures.Input then
         declare Value : constant Input_Result := Read_Function_Input
           (Text, Context, Position, Facts, Catalog, Input_Formal (Parameter), Ordinary_Input, Array_Bindings.Empty_Values);
         begin
            return (if Value.After = 0 then (others => <>) else
              (First => Position, After => Value.After, Reads => Value.Reads, others => <>));
         end;
      end if;
      Target := Procedure_Target_Actual (Text, Context, Position, Facts, Parameter);
      Object := Writable_Identity (Context, Target);
      if not Object.Present then return (others => <>); end if;
      if Catalog.Role in Main_Unit | Package_Routine then
         State := Scalar_Expressions.Private_State_Of (Catalog.Library_Info, Object);
      end if;
      if State /= 0 and then Parameter.Mode = Procedures.Input_Output then Reads.State_Reads (State) := True; end if;
      return (Position, Target.After, Target, Object, State, Reads);
   end Procedure_Payload;

   function Sibling_Disjoint
     (Text : String; Context : Body_Context; Facts : Scalar_Flow; Catalog : Function_Catalog;
      Writable, Sibling : Checked_Actual; Parameter : Procedures.Formal) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Flow (Context, Facts)
         and then Valid_Function_Catalog (Text, Catalog) and then Writable.Object.Present
         and then Sibling.First <= Text'Last + 1;
   function Sibling_Disjoint
     (Text : String; Context : Body_Context; Facts : Scalar_Flow; Catalog : Function_Catalog;
      Writable, Sibling : Checked_Actual; Parameter : Procedures.Formal) return Boolean is
   begin
      if Sibling.Object.Present then return Writable.Object /= Sibling.Object;
      elsif Writable.State /= 0 then return not Sibling.Reads.State_Reads (Writable.State);
      end if;
      declare
         Value : constant Input_Result := Read_Function_Input
           (Text, Context, Sibling.First, Facts, Catalog, Input_Formal (Parameter),
            (Ordinary_Input with delta Watch => Writable.Object), Array_Bindings.Empty_Values);
      begin
         return Sibling.After /= 0 and then Value.After = Sibling.After and then not Value.Reads.Watched_Object;
      end;
   end Sibling_Disjoint;

   function Procedure_Call
     (Text : String; Context : Body_Context; Input : Body_Scan; Catalog : Function_Catalog;
      Locals : Procedures.Metadata; Head : Procedure_Head) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input)
         and then Valid_Function_Catalog (Text, Catalog) and then Procedures.Valid_Metadata (Text, Locals)
         and then Valid_Procedure_Head (Catalog, Locals, Head) and then Head.After in Input.Position + 1 .. Text'Last + 1,
       Post => (Runtime => Procedure_Call'Result.Count = Input.Count and then Valid_Body (Text, Context, Procedure_Call'Result)
         and then (Procedure_Call'Result.Position = 0 or else Procedure_Call'Result.Position > Input.Position),
         Static => (if Procedure_Call'Result.Position /= 0 then
           (declare Effects : constant Procedures.Effect_Summary := Procedure_Signature (Catalog, Locals, Head).Effects;
            begin Procedure_Call'Result.Facts.Path = (Input.Facts.Path with delta
                    Invalid_Rejected => Input.Facts.Path.Invalid_Rejected or Effects.Rejects_Invalid)
              and then Procedure_Call'Result.Output_On_Invalid =
                (Input.Output_On_Invalid or (Input.Facts.Path.Invalid_Reachable and Effects.Output_On_Invalid))
              and then Procedure_Call'Result.Direct_Uses = Input.Direct_Uses
              and then Procedure_Call'Result.Called_Uses = Names.Union (Input.Called_Uses, Effects.Transitive_Uses)
              and then Procedure_Call'Result.Output = (Input.Output or Names.May_Output (Effects.Transitive_Uses)))));
   function Procedure_Call
     (Text : String; Context : Body_Context; Input : Body_Scan; Catalog : Function_Catalog;
      Locals : Procedures.Metadata; Head : Procedure_Head) return Body_Scan is
      Item : constant Procedures.Signature := Procedure_Signature (Catalog, Locals, Head);
      Limit : constant Procedures.Formal_Count := Procedure_Formal_Limit (Catalog, Locals, Head);
      Hidden_Reads : constant Packages.State_Set := (if Head.Origin = Library_Procedure then
        Catalog.Library_Info.Routines (Head.Library_Id).May_Read else Packages.Empty_State_Set);
      Hidden_Writes : constant Packages.State_Set := (if Head.Origin = Library_Procedure then
        Catalog.Library_Info.Routines (Head.Library_Id).May_Write else Packages.Empty_State_Set);
      Writes : Packages.State_Set := Hidden_Writes;
      Result : Body_Scan (Input.Count) := Input;
      Cursor : Literal_Position := Head.After;
      Named : Boolean := False;
   begin
      if not Packages.Within (Hidden_Reads, Catalog.Library_Info.State_Count)
        or else not Packages.Within (Hidden_Writes, Catalog.Library_Info.State_Count)
      then return Invalid_Body (Input); end if;
      if Item.Count > 0 then
         if Item.Formal_First = 0 or else Item.Formal_First > Limit or else Item.Count > Limit - Item.Formal_First + 1
         then return Invalid_Body (Input); end if;
         Cursor := Take_Token (Text, Cursor, Left_Parenthesis);
         if Cursor = 0 then return Invalid_Body (Input); end if;
         declare
            First : constant Procedures.Formal_Index := Item.Formal_First;
            Last : constant Procedures.Formal_Index := First + Item.Count - 1;
            Actuals : Checked_Actuals (First .. Last) := (others => (others => <>));
            Association : Actual_Association;
            Selected : Procedures.Formal_Index;
         begin
            for Ordinal in First .. Last loop
               pragma Loop_Invariant (Cursor in 1 .. Text'Last + 1);
               pragma Loop_Invariant (for all A of Actuals => A.First <= Text'Last + 1
                 and then A.Target.Scalar <= Context.Scalar_Names.Count);
               Association := (if Head.Origin = Local_Procedure then
                 Procedure_Association (Text, Cursor, Locals, First, Last, Ordinal, Named)
                 else Package_Association (Text, Cursor, Catalog.Library_Info, First, Last, Ordinal, Named));
               if Association.Formal = 0 or else Actuals (Association.Formal).After /= 0 then return Invalid_Body (Input); end if;
               Named := Association.Named;
               Selected := Association.Formal;
               Actuals (Selected) := Procedure_Payload (Text, Context, Association.Payload_First, Input.Facts,
                 Catalog, Procedure_Formal (Catalog, Locals, Head, Selected));
               if Actuals (Selected).After = 0 then return Invalid_Body (Input); end if;
               Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Actuals (Selected).Reads);
               if Actuals (Selected).State /= 0 then Writes (Actuals (Selected).State) := True; end if;
               Cursor := Take_Token (Text, Actuals (Selected).After, (if Ordinal = Last then Right_Parenthesis else Comma));
               if Cursor = 0 then return Invalid_Body (Input); end if;
            end loop;
            for I in Actuals'Range loop
               if Actuals (I).After = 0 or else
                 (for some S in 1 .. Catalog.Library_Info.State_Count => Hidden_Writes (S) and then Actuals (I).Reads.State_Reads (S))
               then return Invalid_Body (Input); end if;
               if Actuals (I).Object.Present then
                  Result.Assigned := True;
                  if Actuals (I).State /= 0 and then (Hidden_Reads (Actuals (I).State) or Hidden_Writes (Actuals (I).State))
                  then return Invalid_Body (Input); end if;
                  for J in Actuals'Range loop
                     if I /= J and then not Sibling_Disjoint (Text, Context, Input.Facts, Catalog, Actuals (I),
                       Actuals (J), Procedure_Formal (Catalog, Locals, Head, J))
                     then return Invalid_Body (Input); end if;
                  end loop;
                  if Actuals (I).Target.Scalar /= 0 then
                     Result.Facts.Values (Actuals (I).Target.Scalar) := Procedure_Formal (Catalog, Locals, Head, I).Bounds;
                  end if;
               end if;
            end loop;
         end;
      elsif Take_Token (Text, Cursor, Left_Parenthesis) /= 0 then return Invalid_Body (Input);
      end if;
      Result.Reads.State_Reads := Packages.Union (Result.Reads.State_Reads, Hidden_Reads);
      Result.Called_Uses := Names.Union (Result.Called_Uses, Item.Effects.Transitive_Uses);
      Result.Output_On_Invalid := Result.Output_On_Invalid
        or (Input.Facts.Path.Invalid_Reachable and Item.Effects.Output_On_Invalid);
      Result.Facts.Path.Invalid_Rejected := Result.Facts.Path.Invalid_Rejected or Item.Effects.Rejects_Invalid;
      Result.Output := Result.Output or Names.May_Output (Item.Effects.Transitive_Uses);
      Result.Writes := Packages.Union (Result.Writes, Writes);
      if Head.Origin = Library_Procedure then
         Result.Reads.Direct_Callees (Head.Library_Id) := True;
         for S in 1 .. Catalog.Library_Info.State_Count loop
            if Writes (S) and then Catalog.Library_Info.States (S).Kind = Functions.Integer_Kind
              and then Visible_State (Text, Context, Catalog.Library_Info, S)
            then
               declare Cell : constant Scalar_Expressions.Binding_Count := Scalar_Expressions.Lookup
                 (Text, Context.Scalar_Names, Catalog.Library_Info.States (S).Name.First,
                  Catalog.Library_Info.States (S).Name.After);
               begin
                  if Cell /= 0 then Result.Facts.Values (Cell) := Context.Scalar_Names.Items (Cell).Declared_Bounds; end if;
               end;
            end if;
         end loop;
      end if;
      --  Package procedure statements retain their existing assignment class.
      --  A local procedure with only input parameters has no copy-back.
      Result.Assigned := Result.Assigned or else Head.Origin = Library_Procedure;
      Result.Position := Cursor;
      return (if Cursor > Input.Position and then Valid_Body (Text, Context, Result) then Result else Invalid_Body (Input));
   end Procedure_Call;


   function Basic_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata; Allow_Procedure_Calls : Boolean := True) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Basic_Body'Result)
         and then (Basic_Body'Result.Position = 0
           or else Basic_Body'Result.Position > Scan.Position);
   function Basic_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata; Allow_Procedure_Calls : Boolean := True) return Body_Scan is
      Result : Body_Scan (Scan.Count) := Scan;
      Value : Expression_Result;
      Target : String_Target_Result;
      Character_Value : Value_Result;
      Head : Procedure_Head;
   begin
      if Result.Position = 0 then return Invalid_Body (Scan); end if;
      if Take_Token (Text, Result.Position, Null_Keyword) /= 0 then
         Result := Body_Token (Text, Context, Result, Null_Keyword);
      elsif (not Context.Pure or Context.Procedure_Effects) and then
        (Call_After (Text, Context, Result.Position, Names.Output_Call) /= 0
         or else Call_After (Text, Context, Result.Position, Names.Partial_Output_Call) /= 0)
      then
         declare
            Line : constant Literal_Position := Call_After (Text, Context, Result.Position, Names.Output_Call);
            Operation : constant Names.Operation_Kind :=
              (if Line /= 0 then Names.Output_Call else Names.Partial_Output_Call);
         begin
            Result.Position := (if Line /= 0 then Line else Call_After (Text, Context, Result.Position, Operation));
            Result.Direct_Uses (Operation) := True;
         end;
         Result := Body_Token (Text, Context, Result, Left_Parenthesis);
         Result.Position := Names.Association_After (Text, Result.Position, False);
         Value := Read_String_In_Flow (Text, Context, Result.Position, Result.Facts, Catalog => Catalog);
         if Value.After = 0 or else not Length_Intervals.Fits (Result.Facts.Path, Summary_Of (Value))
         then return Invalid_Body (Scan); end if;
         Result.Output_On_Invalid := Result.Output_On_Invalid or Result.Facts.Path.Invalid_Reachable;
         Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Value.Reads);
         Result.Position := Value.After;
         Result := Body_Token (Text, Context, Result, Right_Parenthesis);
         Result.Output := True;
      elsif (Context.Dynamic_First /= 0 or Context.Procedure_Effects)
        and then Call_After (Text, Context, Result.Position, Names.Reject_Call) /= 0
      then
         Result.Position := Call_After (Text, Context, Result.Position, Names.Reject_Call);
         Result.Direct_Uses (Names.Reject_Call) := True;
         Result.Facts.Path := Paths.Rejected (Result.Facts.Path);
      elsif Scalar_Target (Text, Context, Result.Position) /= 0 then
         Result := Scalar_Assignment_Body (Text, Context, Result, Catalog);
      elsif not Context.Pure and then Array_Target (Text, Context, Result.Position) /= 0 then
         if Context.Array_Names.Items (Array_Target (Text, Context, Result.Position)).Boolean_Elements then
            Result := Boolean_Array_Assignment_Body (Text, Context, Result, Catalog);
         else
            Result := Array_Assignment_Body (Text, Context, Result, Catalog);
         end if;
      elsif Boolean_Target (Text, Context, Result.Position) /= 0 then
         Result := Boolean_Assignment_Body (Text, Context, Result, Catalog);
      else
         if Allow_Procedure_Calls then
            Head := Resolve_Procedure (Text, Context, Catalog, Procedure_Catalog, Result.Position);
            if Head.Origin /= No_Procedure then
               Result := Procedure_Call (Text, Context, Result, Catalog, Procedure_Catalog, Head);
               Result := Body_Token (Text, Context, Result, Semicolon);
               return (if Result.Position > Scan.Position then Result else Invalid_Body (Scan));
            end if;
         end if;
         if Context.Pure then return Invalid_Body (Scan); end if;
         Target := Body_String_Target (Text, Context, Result.Position);
         Result.Position := Target.After;
         Result.Target := Target.Target;
         if Result.Target = 0 then return Invalid_Body (Scan); end if;
         if Context.Names.Items (Result.Target).Is_Character then
            Result := Body_Token (Text, Context, Result, Assignment);
            Character_Value := Character_At
              (Text, Result.Position, Context.Names, Context.Scalar_Names, Context.Array_Names,
               Elaborating => Context.Elaborating, Facts => Result.Facts, Declaration_Count => Context.Declaration_Count,
               Exec_Context => Context, Catalog => Catalog);
            if Character_Value.After = 0 then return Invalid_Body (Scan); end if;
            Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Character_Value.Reads);
            Result.Position := Character_Value.After;
         elsif Take_Token (Text, Result.Position, Left_Parenthesis) /= 0 then
            Character_Value := Indexed_At
              (Text, Scan.Position, Context.Names, Context.Scalar_Names, Context.Array_Names,
               Array_Bindings.Empty_Values, Context.Elaborating, True, Context.Context_First,
               Result.Facts, Context.Declaration_Count, Context, Catalog);
            Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Character_Value.Reads);
            Result.Position := Character_Value.After;
            Result := Body_Token (Text, Context, Result, Assignment);
            Character_Value := Character_At
              (Text, Result.Position, Context.Names, Context.Scalar_Names, Context.Array_Names,
               Elaborating => Context.Elaborating, Facts => Result.Facts, Declaration_Count => Context.Declaration_Count,
               Exec_Context => Context, Catalog => Catalog);
            if Character_Value.After = 0 then return Invalid_Body (Scan); end if;
            Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Character_Value.Reads);
            Result.Position := Character_Value.After;
         else
            Result := Body_Token (Text, Context, Result, Assignment);
            Value := Read_String_In_Flow (Text, Context, Result.Position, Result.Facts, Catalog => Catalog);
            if Value.After = 0
              or else not Length_Intervals.Fits (Result.Facts.Path, Summary_Of (Value))
              or else not Length_Intervals.Same_Length
                (Result.Facts.Path, Summary_Of (Value), Binding_Summary (Context.Names.Items (Result.Target)))
            then return Invalid_Body (Scan); end if;
            Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Value.Reads);
            Result.Position := Value.After;
         end if;
         Result.Assigned := True;
      end if;
      Result := Body_Token (Text, Context, Result, Semicolon);
      if Result.Position <= Scan.Position then return Invalid_Body (Scan); end if;
      return Result;
   end Basic_Body;

   function At_Body_Stop (Text : String; Position : Literal_Position; Stop : Body_Stop)
      return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1;
   function At_Body_Stop (Text : String; Position : Literal_Position; Stop : Body_Stop)
      return Boolean is
     (case Stop is
        when Return_Only => Take_Token (Text, Position, Return_Keyword) /= 0,
        when End_Only => Take_Token (Text, Position, End_Keyword) /= 0,
        when Else_Only => Take_Token (Text, Position, Else_Keyword) /= 0,
        when Arm_Boundary => Take_Token (Text, Position, Elsif_Keyword) /= 0
          or else Take_Token (Text, Position, Else_Keyword) /= 0
          or else Take_Token (Text, Position, End_Keyword) /= 0);

   function Statement_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Statement_Body'Result)
         and then (Statement_Body'Result.Position = 0
           or else Statement_Body'Result.Position > Scan.Position),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Scan.Position, Decreases => 2);
   function Loop_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Loop_Body'Result)
         and then (Loop_Body'Result.Position = 0
           or else Loop_Body'Result.Position > Scan.Position),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Scan.Position, Decreases => 1);
   function Conditional_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Conditional_Body'Result)
         and then (Conditional_Body'Result.Position = 0
           or else Conditional_Body'Result.Position > Scan.Position),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Scan.Position, Decreases => 1);
   function Alternative_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Alternative_Body'Result)
         and then (Alternative_Body'Result.Position = 0
           or else Alternative_Body'Result.Position >= Scan.Position),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Scan.Position, Decreases => 1);

   function Body_Tail_Model
     (Text : String; Context : Body_Context; Scan : Body_Scan; Stop : Body_Stop; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata)
      return Body_Scan
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Valid_Body (Text, Context, Body_Tail_Model'Result)
         and then (Body_Tail_Model'Result.Position = 0
           or else Body_Tail_Model'Result.Position >= Scan.Position),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Scan.Position, Decreases => 3);
   function Body_Tail_Model
     (Text : String; Context : Body_Context; Scan : Body_Scan; Stop : Body_Stop; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata)
      return Body_Scan is
     (if Scan.Position = 0 then Invalid_Body_Model (Scan)
      elsif At_Body_Stop (Text, Scan.Position, Stop) then Scan
      else
        (declare Result : constant Body_Scan (Scan.Count) := Statement_Body (Text, Context, Scan, Catalog, Procedure_Catalog);
         begin (if Result.Position <= Scan.Position then Invalid_Body_Model (Result)
           else Body_Tail_Model (Text, Context, Result, Stop, Catalog, Procedure_Catalog))));
   function Body_Tail
     (Text : String; Context : Body_Context; Scan : Body_Scan; Stop : Body_Stop; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata)
      return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => (Runtime => Valid_Body (Text, Context, Body_Tail'Result)
         and then (Body_Tail'Result.Position = 0 or else Body_Tail'Result.Position >= Scan.Position),
         Static => Body_Tail'Result = Body_Tail_Model (Text, Context, Scan, Stop, Catalog, Procedure_Catalog)),
       --  The executable wrapper also calls its rank-3 ghost model in contracts.
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Scan.Position, Decreases => 4);
   function Body_Tail
     (Text : String; Context : Body_Context; Scan : Body_Scan; Stop : Body_Stop; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata)
      return Body_Scan is
      Result : Body_Scan (Scan.Count) := Scan;
      Before : Literal_Position;
   begin
      while Result.Position /= 0 and then not At_Body_Stop (Text, Result.Position, Stop) loop
         pragma Loop_Invariant (Valid_Body (Text, Context, Result));
         pragma Loop_Invariant (Result.Position >= Scan.Position);
         pragma Loop_Invariant (Static => Body_Tail_Model (Text, Context, Scan, Stop, Catalog, Procedure_Catalog)
           = Body_Tail_Model (Text, Context, Result, Stop, Catalog, Procedure_Catalog));
         pragma Loop_Variant (Increases => Result.Position);
         declare
            --  Keep the model step in an ordinary ghost declaration: the
            --  pinned translator rejects this local inside a declare-expression.
            Next : constant Body_Scan (Scan.Count) :=
              Statement_Body (Text, Context, Result, Catalog, Procedure_Catalog) with Ghost => Static;
            --  Numeric-variant recursive model bodies are available on ordinary
            --  ghost calls, but not on calls occurring inside assertions.
            Tail : constant Body_Scan (Scan.Count) :=
              Body_Tail_Model (Text, Context, Result, Stop, Catalog, Procedure_Catalog) with Ghost => Static;
         begin
            --  The same Statement_Body application supplies the executable step.
            pragma Assert
              (Static => Tail = Body_Tail_Model (Text, Context, Result, Stop, Catalog, Procedure_Catalog)
                and then Tail =
                (if Next.Position <= Result.Position then Invalid_Body_Model (Next)
                 else Body_Tail_Model (Text, Context, Next, Stop, Catalog, Procedure_Catalog)));
            Before := Result.Position;
            Result := Statement_Body (Text, Context, Result, Catalog, Procedure_Catalog);
            pragma Assert
              (Static => Body_Tail_Model (Text, Context, Scan, Stop, Catalog, Procedure_Catalog) =
                (if Result.Position <= Before then Invalid_Body_Model (Result)
                 else Body_Tail_Model (Text, Context, Result, Stop, Catalog, Procedure_Catalog)));
            if Result.Position <= Before then
               pragma Assert
                 (Static => Invalid_Body (Result) =
                    Body_Tail_Model (Text, Context, Scan, Stop, Catalog, Procedure_Catalog));
               return Invalid_Body (Result);
            end if;
         end;
      end loop;
      declare
         Original_Tail : constant Body_Scan (Scan.Count) :=
           Body_Tail_Model (Text, Context, Scan, Stop, Catalog, Procedure_Catalog) with Ghost => Static;
         Tail : constant Body_Scan (Scan.Count) :=
           Body_Tail_Model (Text, Context, Result, Stop, Catalog, Procedure_Catalog) with Ghost => Static;
      begin
         pragma Assert (Static => Original_Tail = Tail);
         if Result.Position = 0 then
            pragma Assert
              (Static => Tail = Body_Tail_Model (Text, Context, Result, Stop, Catalog, Procedure_Catalog)
                and then Tail = Invalid_Body_Model (Result));
            pragma Assert
              (Static => Invalid_Body (Result) =
                 Body_Tail_Model (Text, Context, Scan, Stop, Catalog, Procedure_Catalog));
            return Invalid_Body (Result);
         end if;
         pragma Assert (Static => Tail = Body_Tail_Model (Text, Context, Result, Stop, Catalog, Procedure_Catalog)
           and then Tail = Result);
         --  Expose transitive equality of the interval array separately from
         --  the surrounding scan fields before discharging model equality.
         Lemma_Flow_Equality (Original_Tail.Facts, Tail.Facts);
         Lemma_Flow_Equality (Tail.Facts, Result.Facts);
         pragma Assert (Static => Original_Tail = Result);
         pragma Assert
           (Static => Result = Body_Tail_Model (Text, Context, Scan, Stop, Catalog, Procedure_Catalog));
         return Result;
      end;
   end Body_Tail;

   function Read_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Stop : Body_Stop; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata)
      return Body_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog)
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => (Runtime => Valid_Body (Text, Context, Read_Body'Result)
         and then (Read_Body'Result.Position = 0
           or else Read_Body'Result.Position > Scan.Position),
         Static => Read_Body'Result =
           (if Statement_Body (Text, Context, Scan, Catalog, Procedure_Catalog).Position = 0 then Invalid_Body (Statement_Body (Text, Context, Scan, Catalog, Procedure_Catalog))
            else Body_Tail_Model (Text, Context, Statement_Body (Text, Context, Scan, Catalog, Procedure_Catalog), Stop, Catalog, Procedure_Catalog))),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Scan.Position, Decreases => 3);
   function Read_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Stop : Body_Stop; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata)
      return Body_Scan is
      Result : constant Body_Scan (Scan.Count) := Statement_Body (Text, Context, Scan, Catalog, Procedure_Catalog);
   begin
      if Result.Position = 0 then return Invalid_Body (Result); end if;
      return Body_Tail (Text, Context, Result, Stop, Catalog, Procedure_Catalog);
   end Read_Body;

   function Statement_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Body_Scan is
     (if Scan.Position = 0 then Invalid_Body (Scan)
      elsif Take_Token (Text, Scan.Position, If_Keyword) /= 0
      then Conditional_Body (Text, Context, Scan, Catalog, Procedure_Catalog)
      elsif Take_Token (Text, Scan.Position, For_Keyword) /= 0
      then Loop_Body (Text, Context, Scan, Catalog, Procedure_Catalog) else Basic_Body (Text, Context, Scan, Catalog, Procedure_Catalog));

   function Loop_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Body_Scan is
      Result : Body_Scan (Scan.Count) := Body_Token (Text, Context, Scan, For_Keyword);
      First : constant Literal_Position := Skip_At (Text, Result.Position);
      After : constant Literal_Position := Name_After (Text, First);
      Low, High : Scalar_Expressions.Expression_Result;
      Index_Bounds : Scalars.Interval;
      Definite : Boolean;
   begin
      if First = 0 or else After <= First
        or else (Forbidden_Name (Text, First, After)
          and then not Name_Is (Text, First, After, "string"))
        or else (Context.Dynamic_First /= 0
          and then Name_Is (Text, First, After, "silver_arguments"))
        or else (Context.Package_First /= 0 and then Equal_Name
          (Text, Context.Package_First, Context.Package_After, First, After))
        or else Context.Scalar_Names.Count = Scalar_Expressions.Max_Bindings
      then return Invalid_Body (Scan); end if;
      if Take_Token (Text, After, Of_Keyword) /= 0 then
         if Context.Pure then return Invalid_Body (Scan); end if;
         Result.Position := Take_Token (Text, After, Of_Keyword);
         if Take_Token (Text, Result.Position, Reverse_Keyword) /= 0 then
            Result.Position := Take_Token (Text, Result.Position, Reverse_Keyword);
         end if;
         declare
            Array_First : constant Literal_Position := Skip_At (Text, Result.Position);
            Array_After : constant Literal_Position := Name_After (Text, Array_First);
            Target : constant Array_Bindings.Binding_Count :=
              Array_Target (Text, Context, Result.Position);
         begin
            --  Resolve the constant iterable once, before extending the scope.
            --  Ada hides the new binder's name in its iterator specification.
            if Array_First = 0 or else Array_After <= Array_First
              or else Equal_Name (Text, First, After, Array_First, Array_After)
              or else Target = 0 or else Context.Array_Names.Items (Target).Mutable
              or else Context.Array_Names.Items (Target).Boolean_Elements
            then return Invalid_Body (Scan); end if;
            Result.Position := Take_Token (Text, Array_After, Loop_Keyword);
            Index_Bounds := Context.Array_Names.Items (Target).Component_Bounds;
         end;
         Definite := True;
      else
         Result.Position := Take_Token (Text, After, In_Keyword);
         if Take_Token (Text, Result.Position, Reverse_Keyword) /= 0 then
            Result.Position := Take_Token (Text, Result.Position, Reverse_Keyword);
         end if;
         --  Ada captures bounds in entry flow before body reads are widened.
         declare Shape : constant Scalar_Expressions.Expression_Result :=
           Scalar_Expressions.Read_Array_Attribute (Text, Result.Position, Context.Scalar_Names,
             Context.Array_Names, First, After, Range_Query => True);
         begin
            if Shape.After /= 0 then
               Result.Position := Take_Token (Text, Shape.After, Loop_Keyword);
               Index_Bounds := Shape.Bounds;
               Definite := True;
            else
               Low := Read_Counted_Bound (Text, Context, Result.Position, Scan.Facts, First, After, Catalog => Catalog);
               Result.Position := Take_Token (Text, Low.After, Range_Delimiter);
               High := Read_Counted_Bound (Text, Context, Result.Position, Scan.Facts, First, After, Catalog => Catalog);
               Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Scalar_Expressions.Union_Reads (Low.Reads, High.Reads));
               Result.Position := Take_Token (Text, High.After, Loop_Keyword);
               Index_Bounds :=
                 (if Scalars.Is_Empty (Low.Bounds) or else Scalars.Is_Empty (High.Bounds)
                  then Scalars.Empty else Scalars.Normalize ((Low.Bounds.Lower, High.Bounds.Upper)));
               Definite := not Scalars.Is_Empty (Low.Bounds) and then not Scalars.Is_Empty (High.Bounds)
                 and then Low.Bounds.Upper <= High.Bounds.Lower;
            end if;
         end;
      end if;
      if Result.Position <= Scan.Position then return Invalid_Body (Scan); end if;
      Widen_Into (Context, Result.Facts);
      pragma Assert (Static => Valid_Flow (Context, Result.Facts));
      declare
         Inner : Body_Context := Context;
         Inner_Scan : Body_Scan (Scan.Count + 1);
      begin
         --  Update the copied environment in place. Returning a complete
         --  fixed-size environment from Append adds one large stack temporary
         --  per nested loop, although only this last slot changes.
         Inner.Scalar_Names.Count := Context.Scalar_Names.Count + 1;
         Inner.Scalar_Names.Items (Inner.Scalar_Names.Count) :=
           (First, After, Index_Bounds, False, Index_Bounds, False, 0, 0);
         Inner_Scan.Position := Result.Position;
         Inner_Scan.Target := Result.Target;
         Inner_Scan.Capacity := Result.Capacity;
         Inner_Scan.Assigned := Result.Assigned;
         Inner_Scan.Output := Result.Output;
         Inner_Scan.Reads := Result.Reads;
         Inner_Scan.Writes := Result.Writes;
         Inner_Scan.Direct_Uses := Result.Direct_Uses;
         Inner_Scan.Called_Uses := Result.Called_Uses;
         Inner_Scan.Output_On_Invalid := Result.Output_On_Invalid;
         Inner_Scan.Facts.Path :=
           (if Scalars.Is_Empty (Index_Bounds) then Paths.Empty_Context else Result.Facts.Path);
         Inner_Scan.Facts.Values := (others => Scalars.Empty);
         for Index in Result.Facts.Values'Range loop
            pragma Loop_Invariant
              (Static => (for all Done in Result.Facts.Values'First .. Index - 1 =>
                Inner_Scan.Facts.Values (Done) = Result.Facts.Values (Done)));
            Inner_Scan.Facts.Values (Index) := Result.Facts.Values (Index);
         end loop;
         --  Expose the copied prefix and fresh immutable index separately.
         pragma Assert (Static =>
           (for all Index in Result.Facts.Values'Range =>
              Inner_Scan.Facts.Values (Index) = Result.Facts.Values (Index)));
         pragma Assert (Static =>
           (for all Index in 1 .. Context.Scalar_Names.Count =>
              Inner.Scalar_Names.Items (Index) = Context.Scalar_Names.Items (Index)));
         pragma Assert (Static =>
           Inner.Declaration_Count = Context.Declaration_Count);
         Inner_Scan.Facts.Values (Inner_Scan.Count) := Index_Bounds;
         pragma Assert (Static =>
           not Inner.Scalar_Names.Items (Inner_Scan.Count).Mutable);
         pragma Assert (Static =>
           Inner_Scan.Count > Inner.Declaration_Count);
         pragma Assert (Static =>
           Included (Inner_Scan.Facts.Values (Inner_Scan.Count),
                     Inner.Scalar_Names.Items (Inner_Scan.Count).Bounds));
         pragma Assert (Static => Valid_Flow (Inner, Inner_Scan.Facts));
         Inner_Scan := Read_Body (Text, Inner, Inner_Scan, End_Only, Catalog, Procedure_Catalog);
         if Inner_Scan.Position <= Scan.Position then return Invalid_Body (Scan); end if;
         Result.Position := Inner_Scan.Position;
         Result.Target := Inner_Scan.Target;
         Result.Capacity := Inner_Scan.Capacity;
         Result.Assigned := Inner_Scan.Assigned;
         Result.Output := Inner_Scan.Output;
         Result.Reads := Inner_Scan.Reads;
         Result.Writes := Inner_Scan.Writes;
         Result.Direct_Uses := Inner_Scan.Direct_Uses;
         Result.Called_Uses := Inner_Scan.Called_Uses;
         Result.Output_On_Invalid := Inner_Scan.Output_On_Invalid;
         if Scalars.Is_Empty (Index_Bounds) then
            Result.Facts := Scan.Facts;
         elsif Definite then
            Result.Facts.Path := Inner_Scan.Facts.Path;
         else
            Result.Facts.Path := Paths.Join (Scan.Facts.Path, Inner_Scan.Facts.Path);
         end if;
         --  Result keeps widened mutables and the entry outer-index intervals.
      end;
      Result := Body_Token (Text, Context, Result, End_Keyword);
      Result := Body_Token (Text, Context, Result, Loop_Keyword);
      Result := Body_Token (Text, Context, Result, Semicolon);
      if Result.Position <= Scan.Position then return Invalid_Body (Scan); end if;
      return Result;
   end Loop_Body;

   function Conditional_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Body_Scan is
      Result : Body_Scan (Scan.Count) := Body_Token (Text, Context, Scan, If_Keyword);
      Condition : Condition_Result (Scan.Count);
      Yes : Scalar_Flow (Scan.Count);
   begin
      Read_Condition_Into (Text, Context, Result.Position, Result.Facts, Condition, Catalog => Catalog);
      Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Condition.Reads);
      Result.Position := Condition.After;
      Result.Facts := Condition.When_True;
      Result := Body_Token (Text, Context, Result, Then_Keyword);
      if Result.Position <= Scan.Position then return Invalid_Body (Scan); end if;
      Result := Read_Body (Text, Context, Result, Arm_Boundary, Catalog, Procedure_Catalog);
      if Result.Position <= Scan.Position then return Invalid_Body (Scan); end if;
      Yes := Result.Facts;
      pragma Assert (Static => Valid_Flow (Context, Yes));
      Result.Facts := Condition.When_False;
      Result := Alternative_Body (Text, Context, Result, Catalog, Procedure_Catalog);
      pragma Assert (Static => Valid_Flow (Context, Result.Facts));
      Lemma_Joined_Flow (Context, Result.Facts, Yes);
      Join_Into (Result.Facts, Yes);
      pragma Assert (Static => Valid_Flow (Context, Result.Facts));
      Result := Body_Token (Text, Context, Result, End_Keyword);
      Result := Body_Token (Text, Context, Result, If_Keyword);
      Result := Body_Token (Text, Context, Result, Semicolon);
      if Result.Position <= Scan.Position then return Invalid_Body (Scan); end if;
      return Result;
   end Conditional_Body;

   function Alternative_Body
     (Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Body_Scan is
      Result : Body_Scan (Scan.Count) := Scan;
      Condition : Condition_Result (Scan.Count);
      Yes : Scalar_Flow (Scan.Count);
   begin
      if Scan.Position = 0 then return Invalid_Body (Scan); end if;
      if Take_Token (Text, Scan.Position, Elsif_Keyword) /= 0 then
         Result := Body_Token (Text, Context, Result, Elsif_Keyword);
         Read_Condition_Into (Text, Context, Result.Position, Result.Facts, Condition, Catalog => Catalog);
         Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Condition.Reads);
         Result.Position := Condition.After;
         Result.Facts := Condition.When_True;
         Result := Body_Token (Text, Context, Result, Then_Keyword);
         if Result.Position <= Scan.Position then return Invalid_Body (Scan); end if;
         Result := Read_Body (Text, Context, Result, Arm_Boundary, Catalog, Procedure_Catalog);
         if Result.Position <= Scan.Position then return Invalid_Body (Scan); end if;
         Yes := Result.Facts;
         pragma Assert (Static => Valid_Flow (Context, Yes));
         Result.Facts := Condition.When_False;
         Result := Alternative_Body (Text, Context, Result, Catalog, Procedure_Catalog);
         pragma Assert (Static => Valid_Flow (Context, Result.Facts));
         Lemma_Joined_Flow (Context, Result.Facts, Yes);
         Join_Into (Result.Facts, Yes);
         pragma Assert (Static => Valid_Flow (Context, Result.Facts));
         return Result;
      elsif Take_Token (Text, Scan.Position, Else_Keyword) /= 0 then
         Result := Body_Token (Text, Context, Result, Else_Keyword);
         if Result.Position <= Scan.Position then return Invalid_Body (Scan); end if;
         return Read_Body (Text, Context, Result, End_Only, Catalog, Procedure_Catalog);
      elsif Take_Token (Text, Scan.Position, End_Keyword) /= 0 then
         return Scan;
      else
         return Invalid_Body (Scan);
      end if;
   end Alternative_Body;

   function Hidden_Word (Text : String; State : Parser_State; Word : String) return Boolean is
     (Function_Hides (Text, State.Functions, Word)
      or else (for some Index in 1 .. State.Procedures.Count =>
        Name_Is (Text, State.Procedures.Items (Index).First, State.Procedures.Items (Index).After, Word))
      or else (for some I in 1 .. State.Names.Count =>
        Name_Is (Text, State.Names.Items (I).First, State.Names.Items (I).After, Word))
      or else (for some I in 1 .. State.Scalar_Names.Count =>
        State.Scalar_Names.Items (I).Qualifier_First = 0 and then
        Name_Is (Text, State.Scalar_Names.Items (I).First, State.Scalar_Names.Items (I).After, Word))
      or else (for some I in 1 .. State.Boolean_Names.Count =>
        State.Boolean_Names.Items (I).Qualifier_First = 0 and then
        Name_Is (Text, State.Boolean_Names.Items (I).First, State.Boolean_Names.Items (I).After, Word))
      or else (for some I in 1 .. State.Array_Names.Names.Count =>
        Name_Is (Text, State.Array_Names.Names.Items (I).First, State.Array_Names.Names.Items (I).After, Word))
      or else (for some I in 1 .. State.Array_Names.Names.Types.Count =>
        Name_Is (Text, State.Array_Names.Names.Types.Items (I).First,
                 State.Array_Names.Names.Types.Items (I).After, Word))
      or else (for some I in 1 .. State.Subtype_Names.Count =>
        State.Subtype_Names.Items (I).Qualifier_First = 0 and then
        Name_Is (Text, State.Subtype_Names.Items (I).First, State.Subtype_Names.Items (I).After, Word)))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State)
         and then Word'First = 1 and then Word'Length in 1 .. Max_Source_Length;
   function Hidden_Outer (Text : String; State : Parser_State) return Hidden_Marks is
     (Integer_Hidden => State.Hiding.Integer_Hidden or Hidden_Word (Text, State, "integer"),
      Boolean_Hidden => State.Hiding.Boolean_Hidden or Hidden_Word (Text, State, "boolean"),
      Character_Hidden => State.Hiding.Character_Hidden or Hidden_Word (Text, State, "character"),
      True_Hidden => State.Hiding.True_Hidden or Hidden_Word (Text, State, "true"),
      False_Hidden => State.Hiding.False_Hidden or Hidden_Word (Text, State, "false"),
      IO_Hidden => State.Hiding.IO_Hidden or Hidden_Word (Text, State, "silver_io"),
      Arguments_Hidden => State.Hiding.Arguments_Hidden or Hidden_Word (Text, State, "silver_arguments"),
      Hidden_Calls => (for Op in Names.Operation_Kind =>
        State.Hiding.Hidden_Calls (Op) or Hidden_Word (Text, State, Names.Operation_Name (Op))))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State);
   function Hide_Name
     (Text : String; Hiding : Hidden_Marks; First, After : Literal_Position)
      return Hidden_Marks is
     (Integer_Hidden => Hiding.Integer_Hidden or Name_Is (Text, First, After, "integer"),
      Boolean_Hidden => Hiding.Boolean_Hidden or Name_Is (Text, First, After, "boolean"),
      Character_Hidden => Hiding.Character_Hidden or Name_Is (Text, First, After, "character"),
      True_Hidden => Hiding.True_Hidden or Name_Is (Text, First, After, "true"),
      False_Hidden => Hiding.False_Hidden or Name_Is (Text, First, After, "false"),
      IO_Hidden => Hiding.IO_Hidden or Name_Is (Text, First, After, "silver_io"),
      Arguments_Hidden => Hiding.Arguments_Hidden or Name_Is (Text, First, After, "silver_arguments"),
      Hidden_Calls => (for Op in Names.Operation_Kind =>
        Hiding.Hidden_Calls (Op) or Name_Is (Text, First, After, Names.Operation_Name (Op))))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then First > 0 and then After > First and then After <= Text'Last + 1;
   type Function_Type_Result is record
      After : Literal_Position;
      Kind : Functions.Scalar_Kind;
      Bounds : Scalars.Interval;
      Type_Id : Array_Bindings.Type_Count := 0;
   end record;
   function Function_Type_At
     (Text : String; State : Parser_State; Position : Literal_Position) return Function_Type_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_State (Text, State),
       Post => (Runtime => Function_Type_At'Result.After = 0
         or else (Function_Type_At'Result.After in Position + 1 .. Text'Last + 1
           and then not Scalars.Is_Empty (Function_Type_At'Result.Bounds)),
         Static => (if Function_Type_At'Result.After /= 0 then
           Skip_At (Text, Position) < Function_Type_At'Result.After));
   function Function_Type_At
     (Text : String; State : Parser_State; Position : Literal_Position) return Function_Type_Result is
     (declare Integer_Type : constant Scalar_Constraint_Result := Scalar_Type_At (Text, State, Position);
       First : constant Literal_Position := Skip_At (Text, Position);
       After : constant Literal_Position := Take_Token (Text, First, Boolean_Name);
      begin (if Integer_Type.After /= 0 then
        (Integer_Type.After, Functions.Integer_Kind, Integer_Type.Bounds, 0)
       elsif After = 0 or else State.Hiding.Boolean_Hidden
         or else Lookup_Name (Text, State.Names, First, After) /= 0
         or else Scalar_Expressions.Lookup (Text, State.Scalar_Names, First, After) /= 0
         or else Lookup_Boolean (Text, State.Boolean_Names, First, After) /= 0
         or else Lookup_Subtype (Text, State.Subtype_Names, First, After) /= 0
         or else Array_Bindings.Lookup (Text, State.Array_Names.Names, First, After) /= 0
           or else Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, First, After) /= 0
         or else Functions.Lookup (Text, State.Functions, First, After) /= 0
           or else Procedures.Lookup (Text, State.Procedures, First, After) /= 0
         or else Formal_Hides (Text, State, First, After)
       then (0, Functions.Integer_Kind, Scalars.Empty, 0)
       else (After, Functions.Boolean_Kind, Scalars.Full, 0)));
   function Formal_Type_At
     (Text : String; State : Parser_State; Position : Literal_Position) return Function_Type_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_State (Text, State),
       Post => (Runtime => Formal_Type_At'Result.After = 0
         or else (Formal_Type_At'Result.After in Position + 1 .. Text'Last + 1
           and then not Scalars.Is_Empty (Formal_Type_At'Result.Bounds)
           and then Formal_Type_At'Result.Type_Id <= State.Array_Names.Names.Types.Count),
         Static => (if Formal_Type_At'Result.After /= 0 then
           Skip_At (Text, Position) < Formal_Type_At'Result.After));
   function Formal_Type_At
     (Text : String; State : Parser_State; Position : Literal_Position) return Function_Type_Result is
     (declare Type_Id : constant Array_Bindings.Type_Count := Array_Type_At (Text, State, Position);
      begin (if Type_Id = 0 then Function_Type_At (Text, State, Position)
       else (Name_After (Text, Skip_At (Text, Position)), Functions.Integer_Kind,
             State.Array_Names.Names.Types.Items (Type_Id).Component_Bounds, Type_Id)));
   type Parameter_Step_Result is record
      State : Parser_State;
      Closed : Boolean;
   end record;
   function Parameter_Step
     (Text : String; State : Parser_State; Arguments : Boolean) return Parameter_Step_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Parameter_Step'Result.State)
         and then (Parameter_Step'Result.State.Position = 0
           or else (Parameter_Step'Result.State.Position > State.Position
             and then Parameter_Step'Result.State.Functions.Count = State.Functions.Count
             and then Parameter_Step'Result.State.Functions.Parameter_Count = State.Functions.Parameter_Count + 1
             and then Parameter_Step'Result.State.First_Parameter = State.First_Parameter
             and then Parameter_Step'Result.State.Pure = State.Pure));
   function Parameter_Step
     (Text : String; State : Parser_State; Arguments : Boolean) return Parameter_Step_Result is
     (declare First : constant Literal_Position := Skip_At (Text, State.Position);
       After : constant Literal_Position := Name_After (Text, First);
       Start : constant Literal_Position := Take_Token (Text, Take_Token (Text, After, Colon), In_Keyword);
       Value : constant Function_Type_Result := Formal_Type_At (Text, State, Start);
      begin (if not New_Name_Allowed (Text, State, First, After, Arguments)
        or else Start = 0 or else Value.After <= State.Position
        or else State.Functions.Parameter_Count = Functions.Max_Formals
        or else Equal_Name (Text, First, After, Skip_At (Text, Start), Value.After)
       then (Invalid_State, False)
       else (declare Next : constant Parser_State :=
         (State with delta Position => Value.After,
          Functions => Functions.Append_Formal (State.Functions, (First, After, Value.Kind, Value.Bounds, Value.Type_Id)),
          Hiding => Hide_Name (Text, State.Hiding, First, After));
        Separator : constant Literal_Position := Take_Token (Text, Value.After, Semicolon);
        Close : constant Literal_Position := Take_Token (Text, Value.After, Right_Parenthesis);
        begin (if Close /= 0 then ((Next with delta Position => Close), True)
         elsif Separator > State.Position then ((Next with delta Position => Separator), False)
         else (Invalid_State, False)))));
   function Parameters_Model
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Parameters_Model'Result)
         and then (Parameters_Model'Result.Position = 0
           or else (Parameters_Model'Result.Position > State.Position
             and then Parameters_Model'Result.Functions.Count = State.Functions.Count
             and then Parameters_Model'Result.Functions.Parameter_Count > State.Functions.Parameter_Count
             and then Parameters_Model'Result.First_Parameter = State.First_Parameter
             and then Parameters_Model'Result.Pure = State.Pure)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position);
   function Parameters_Model
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State is
     (declare Next : constant Parameter_Step_Result := Parameter_Step (Text, State, Arguments);
      begin (if Next.State.Position = 0 then Invalid_State
       elsif Next.Closed then Next.State
       else Parameters_Model (Text, Next.State, Arguments)));
   function Parameters_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => (Runtime => Valid_State (Text, Parameters_At'Result)
         and then (Parameters_At'Result.Position = 0
           or else (Parameters_At'Result.Position > State.Position
             and then Parameters_At'Result.Functions.Count = State.Functions.Count
             and then Parameters_At'Result.Functions.Parameter_Count > State.Functions.Parameter_Count
             and then Parameters_At'Result.First_Parameter = State.First_Parameter
             and then Parameters_At'Result.Pure = State.Pure)),
         Static => Parameters_At'Result = Parameters_Model (Text, State, Arguments));
   function Parameters_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State is
      Current : Parser_State := State;
   begin
      loop
         pragma Loop_Invariant (Valid_State (Text, Current));
         pragma Loop_Invariant (Current.Position >= State.Position);
         pragma Loop_Invariant (Current.Functions.Count = State.Functions.Count);
         pragma Loop_Invariant (Current.Functions.Parameter_Count >= State.Functions.Parameter_Count);
         pragma Loop_Invariant (Current.First_Parameter = State.First_Parameter);
         pragma Loop_Invariant (Current.Pure = State.Pure);
         pragma Loop_Invariant (Static => Parameters_Model (Text, State, Arguments) =
           Parameters_Model (Text, Current, Arguments));
         pragma Loop_Variant (Increases => Current.Position);
         declare Next : constant Parameter_Step_Result := Parameter_Step (Text, Current, Arguments);
         begin
            if Next.State.Position = 0 then return Invalid_State; end if;
            if Next.Closed then return Next.State; end if;
            Current := Next.State;
         end;
      end loop;
   end Parameters_At;
   function Function_Local_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Function_Local_At'Result)
         and then (Function_Local_At'Result.Position = 0
           or else (Function_Local_At'Result.Position > State.Position
             and then Function_Local_At'Result.Functions = State.Functions
             and then Function_Local_At'Result.Procedures = State.Procedures
             and then Function_Local_At'Result.First_Procedure_Parameter = State.First_Procedure_Parameter
             and then Function_Local_At'Result.First_Parameter = State.First_Parameter
             and then Function_Local_At'Result.Pure = State.Pure));
   function Function_Local_At
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State is
     (declare Scalar : constant Parser_State := Scalar_Declaration_At (Text, State, Arguments, Catalog);
       Flag : constant Parser_State := Boolean_Declaration_At (Text, State, Arguments, Catalog);
      begin (if Scalar.Position /= 0 then Scalar else Flag));
   function Function_Locals_Model
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Function_Locals_Model'Result)
         and then (Function_Locals_Model'Result.Position = 0
           or else (Function_Locals_Model'Result.Position >= State.Position
             and then Function_Locals_Model'Result.Functions = State.Functions
             and then Function_Locals_Model'Result.Procedures = State.Procedures
             and then Function_Locals_Model'Result.First_Procedure_Parameter = State.First_Procedure_Parameter
             and then Function_Locals_Model'Result.First_Parameter = State.First_Parameter
             and then Function_Locals_Model'Result.Pure = State.Pure)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position);
   function Function_Locals_Model
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State is
     (if State.Position = 0 then Invalid_State
      elsif Take_Token (Text, State.Position, Begin_Keyword) /= 0 then State
      else (declare Next : constant Parser_State := Function_Local_At (Text, State, Arguments, Catalog);
       begin (if Next.Position = 0 then Invalid_State
              else Function_Locals_Model (Text, Next, Arguments, Catalog))));
   function Function_Locals
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_State (Text, State),
       Post => (Runtime => Valid_State (Text, Function_Locals'Result)
         and then (Function_Locals'Result.Position = 0
           or else (Function_Locals'Result.Position >= State.Position
             and then Function_Locals'Result.Functions = State.Functions
             and then Function_Locals'Result.Procedures = State.Procedures
             and then Function_Locals'Result.First_Procedure_Parameter = State.First_Procedure_Parameter
             and then Function_Locals'Result.First_Parameter = State.First_Parameter
             and then Function_Locals'Result.Pure = State.Pure)),
         Static => Function_Locals'Result = Function_Locals_Model (Text, State, Arguments, Catalog));
   function Function_Locals
     (Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State is
      Current : Parser_State := State;
   begin
      while Current.Position /= 0 loop
         pragma Loop_Invariant (Valid_State (Text, Current));
         pragma Loop_Invariant (Current.Position >= State.Position);
         pragma Loop_Invariant (Current.Functions = State.Functions);
         pragma Loop_Invariant (Current.Procedures = State.Procedures);
         pragma Loop_Invariant (Current.First_Procedure_Parameter = State.First_Procedure_Parameter);
         pragma Loop_Invariant (Current.First_Parameter = State.First_Parameter);
         pragma Loop_Invariant (Current.Pure = State.Pure);
         pragma Loop_Invariant (Static => Function_Locals_Model (Text, State, Arguments, Catalog) =
           Function_Locals_Model (Text, Current, Arguments, Catalog));
         pragma Loop_Variant (Increases => Current.Position);
         if Take_Token (Text, Current.Position, Begin_Keyword) /= 0 then return Current; end if;
         Current := Function_Local_At (Text, Current, Arguments, Catalog);
      end loop;
      return Invalid_State;
   end Function_Locals;
   function Append_Array_Parameter_Model
     (Frame : Parser_State; First, After : Literal_Position;
      Type_Id : Array_Bindings.Type_Count) return Parser_State
     with Ghost => Static, Global => null;
   function Append_Array_Parameter_Model
     (Frame : Parser_State; First, After : Literal_Position;
      Type_Id : Array_Bindings.Type_Count) return Parser_State is
     (if Type_Id = 0 or else Type_Id > Frame.Array_Names.Names.Types.Count
        or else Frame.Array_Names.Names.Count = Array_Bindings.Max_Bindings
        or else not Array_Bindings.Valid_Type (Frame.Array_Names.Names.Types.Items (Type_Id))
        or else (Frame.Array_Names.Names.Count > 0 and then
          Frame.Array_Names.Names.Items (Frame.Array_Names.Names.Count).View_Slot = 0)
      then Invalid_State
      else (declare Item : constant Array_Bindings.Array_Type := Frame.Array_Names.Names.Types.Items (Type_Id);
        Slot : constant Array_Bindings.Binding_Index := Frame.Array_Names.Names.Count + 1;
        Length : constant Array_Bindings.Element_Count := Array_Bindings.Element_Count
          (Scalars.Wide (Item.Bounds.Upper) - Scalars.Wide (Item.Bounds.Lower) + 1);
       begin (Frame with delta Array_Names => (Frame.Array_Names with delta Names =>
         (Frame.Array_Names.Names with delta Count => Slot,
          Items => (Frame.Array_Names.Names.Items with delta Slot =>
            (First, After, Item.Bounds, 0, Length, False, Item.Component_Bounds, False, Type_Id, Slot)))))));

   function Append_Array_Parameter
     (Frame : Parser_State; First, After : Literal_Position;
      Type_Id : Array_Bindings.Type_Count) return Parser_State
     with Global => null,
       Post => (Static => Append_Array_Parameter'Result =
         Append_Array_Parameter_Model (Frame, First, After, Type_Id)
         and then Same_Parser_State (Append_Array_Parameter'Result,
           Append_Array_Parameter_Model (Frame, First, After, Type_Id)));
   function Append_Array_Parameter
     (Frame : Parser_State; First, After : Literal_Position;
      Type_Id : Array_Bindings.Type_Count) return Parser_State is
      Result : constant Parser_State :=
        (if Type_Id = 0 or else Type_Id > Frame.Array_Names.Names.Types.Count
        or else Frame.Array_Names.Names.Count = Array_Bindings.Max_Bindings
        or else not Array_Bindings.Valid_Type (Frame.Array_Names.Names.Types.Items (Type_Id))
        or else (Frame.Array_Names.Names.Count > 0 and then
          Frame.Array_Names.Names.Items (Frame.Array_Names.Names.Count).View_Slot = 0)
      then Invalid_State
      else (declare Item : constant Array_Bindings.Array_Type := Frame.Array_Names.Names.Types.Items (Type_Id);
        Slot : constant Array_Bindings.Binding_Index := Frame.Array_Names.Names.Count + 1;
        Length : constant Array_Bindings.Element_Count := Array_Bindings.Element_Count
          (Scalars.Wide (Item.Bounds.Upper) - Scalars.Wide (Item.Bounds.Lower) + 1);
       begin (Frame with delta Array_Names => (Frame.Array_Names with delta Names =>
         (Frame.Array_Names.Names with delta Count => Slot,
          Items => (Frame.Array_Names.Names.Items with delta Slot =>
            (First, After, Item.Bounds, 0, Length, False, Item.Component_Bounds, False, Type_Id, Slot)))))));
      Model_Result : constant Parser_State :=
        Append_Array_Parameter_Model (Frame, First, After, Type_Id) with Ghost => Static;
   begin
      pragma Assert (Static => Result = Model_Result);
      Lemma_Parser_State_Same (Result, Model_Result);
      return Result;
   end Append_Array_Parameter;

   function Append_Parameter (Frame : Parser_State; Parameter : Functions.Formal) return Parser_State is
     (if Parameter.Type_Id /= 0 then
        Append_Array_Parameter (Frame, Parameter.First, Parameter.After, Parameter.Type_Id)
      elsif Parameter.Kind = Functions.Integer_Kind then
        (if Frame.Scalar_Names.Count = Scalar_Expressions.Max_Bindings then Invalid_State
         else (Frame with delta Scalar_Names => Scalar_Expressions.Append
           (Frame.Scalar_Names, (Parameter.First, Parameter.After, Parameter.Bounds,
                               False, Parameter.Bounds, False, 0, 0))))
      else (if Frame.Boolean_Names.Count = Max_Boolean_Bindings then Invalid_State
       else (Frame with delta Boolean_Names =>
         (Count => Frame.Boolean_Names.Count + 1,
          Items => (Frame.Boolean_Names.Items with delta Frame.Boolean_Names.Count + 1 =>
            (Parameter.First, Parameter.After, False, 0, 0, False, False))))))
     with Global => null;
   subtype Parameter_Cursor is Positive range 1 .. Functions.Max_Formals + 1;
   function Parameter_Frame_Model
     (Frame : Parser_State; Index : Parameter_Cursor) return Parser_State
     with Ghost => Static, Global => null,
       Pre => Index <= Frame.Functions.Parameter_Count + 1,
       Subprogram_Variant => (Decreases => Functions.Max_Formals + 1 - Index);
   function Parameter_Frame_Model
     (Frame : Parser_State; Index : Parameter_Cursor) return Parser_State is
     (if Frame.Position = 0 then Invalid_State
      elsif Index > Frame.Functions.Parameter_Count then Frame
      else (declare Next : constant Parser_State := Append_Parameter (Frame, Frame.Functions.Parameters (Index));
       begin (if Next.Position = 0 then Invalid_State
              else Parameter_Frame_Model (Next, Index + 1))));
   function Parameter_Frame (Text : String; Frame : Parser_State) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Frame.First_Parameter > 0,
       Post => (Runtime => Valid_State (Text, Parameter_Frame'Result)
         and then (Parameter_Frame'Result.Position = 0
           or else (Parameter_Frame'Result.Position = Frame.Position
             and then Parameter_Frame'Result.Functions = Frame.Functions
             and then Parameter_Frame'Result.Scalar_Names.Count >= Frame.Scalar_Names.Count
             and then Parameter_Frame'Result.Boolean_Names.Count >= Frame.Boolean_Names.Count)),
         Static => Parameter_Frame'Result = Parameter_Frame_Model (Frame, Frame.First_Parameter));
   function Parameter_Frame (Text : String; Frame : Parser_State) return Parser_State is
      Result : Parser_State := Frame;
      Index : Parameter_Cursor := Frame.First_Parameter;
   begin
      if Frame.Position = 0 then return Invalid_State; end if;
      while Index <= Frame.Functions.Parameter_Count loop
         pragma Loop_Invariant (Index in Frame.First_Parameter .. Frame.Functions.Parameter_Count + 1);
         pragma Loop_Invariant (Result.Functions = Frame.Functions);
         pragma Loop_Invariant (Result.Position = Frame.Position);
         pragma Loop_Invariant (Result.Scalar_Names.Count >= Frame.Scalar_Names.Count);
         pragma Loop_Invariant (Result.Boolean_Names.Count >= Frame.Boolean_Names.Count);
         pragma Loop_Invariant (Valid_State (Text, Result));
         pragma Loop_Invariant (Static => Parameter_Frame_Model (Frame, Frame.First_Parameter) =
           Parameter_Frame_Model (Result, Index));
         pragma Loop_Variant (Increases => Index);
         Result := Append_Parameter (Result, Frame.Functions.Parameters (Index));
         if Result.Position = 0 then return Invalid_State; end if;
         Index := Index + 1;
      end loop;
      return Result;
   end Parameter_Frame;
   type Procedure_Parameter_Step_Result is record
      State : Parser_State;
      Closed : Boolean;
   end record;
   function Procedure_Parameter_Step
     (Text : String; State : Parser_State; Arguments : Boolean) return Procedure_Parameter_Step_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Procedure_Parameter_Step'Result.State)
         and then (Procedure_Parameter_Step'Result.State.Position = 0
           or else (Procedure_Parameter_Step'Result.State.Position > State.Position
             and then Procedure_Parameter_Step'Result.State.Procedures.Count = State.Procedures.Count
             and then Procedure_Parameter_Step'Result.State.Functions = State.Functions
             and then Procedure_Parameter_Step'Result.State.Procedures.Parameter_Count = State.Procedures.Parameter_Count + 1
             and then Procedure_Parameter_Step'Result.State.First_Procedure_Parameter = State.First_Procedure_Parameter
             and then Procedure_Parameter_Step'Result.State.Pure = State.Pure));
   function Procedure_Parameter_Step
     (Text : String; State : Parser_State; Arguments : Boolean) return Procedure_Parameter_Step_Result is
     (declare First : constant Literal_Position := Skip_At (Text, State.Position);
       After : constant Literal_Position := Name_After (Text, First);
       Colon_End : constant Literal_Position := Take_Token (Text, After, Colon);
       In_End : constant Literal_Position := Take_Token (Text, Colon_End, In_Keyword);
       Out_End : constant Literal_Position := Take_Token
         (Text, (if In_End = 0 then Colon_End else In_End), Out_Keyword);
       Mode : constant Procedures.Parameter_Mode :=
         (if In_End = 0 then Procedures.Output
          elsif Out_End = 0 then Procedures.Input else Procedures.Input_Output);
       Start : constant Literal_Position := (if Out_End /= 0 then Out_End else In_End);
       Value : constant Function_Type_Result := Formal_Type_At (Text, State, Start);
      begin (if not New_Name_Allowed (Text, State, First, After, Arguments)
        or else Start = 0 or else Value.After <= State.Position
        or else (Value.Type_Id /= 0 and then Mode /= Procedures.Input)
        or else State.Procedures.Parameter_Count = Procedures.Max_Formals
        or else Equal_Name (Text, First, After, Skip_At (Text, Start), Value.After)
       then (Invalid_State, False)
       else (declare Next : constant Parser_State :=
         (State with delta Position => Value.After,
          Procedures => Procedures.Append_Formal (State.Procedures, (First, After, Value.Kind, Value.Bounds, Value.Type_Id, Mode)),
          Hiding => Hide_Name (Text, State.Hiding, First, After));
        Separator : constant Literal_Position := Take_Token (Text, Value.After, Semicolon);
        Close : constant Literal_Position := Take_Token (Text, Value.After, Right_Parenthesis);
        begin (if Close /= 0 then ((Next with delta Position => Close), True)
         elsif Separator > State.Position then ((Next with delta Position => Separator), False)
         else (Invalid_State, False)))));
   function Procedure_Parameters_Model
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => Valid_State (Text, Procedure_Parameters_Model'Result)
         and then (Procedure_Parameters_Model'Result.Position = 0
           or else (Procedure_Parameters_Model'Result.Position > State.Position
             and then Procedure_Parameters_Model'Result.Procedures.Count = State.Procedures.Count
             and then Procedure_Parameters_Model'Result.Functions = State.Functions
             and then Procedure_Parameters_Model'Result.Procedures.Parameter_Count > State.Procedures.Parameter_Count
             and then Procedure_Parameters_Model'Result.First_Procedure_Parameter = State.First_Procedure_Parameter
             and then Procedure_Parameters_Model'Result.Pure = State.Pure)),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position);
   function Procedure_Parameters_Model
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State is
     (declare Next : constant Procedure_Parameter_Step_Result := Procedure_Parameter_Step (Text, State, Arguments);
      begin (if Next.State.Position = 0 then Invalid_State
       elsif Next.Closed then Next.State
       else Procedure_Parameters_Model (Text, Next.State, Arguments)));
   function Procedure_Parameters_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, State),
       Post => (Runtime => Valid_State (Text, Procedure_Parameters_At'Result)
         and then (Procedure_Parameters_At'Result.Position = 0
           or else (Procedure_Parameters_At'Result.Position > State.Position
             and then Procedure_Parameters_At'Result.Procedures.Count = State.Procedures.Count
             and then Procedure_Parameters_At'Result.Functions = State.Functions
             and then Procedure_Parameters_At'Result.Procedures.Parameter_Count > State.Procedures.Parameter_Count
             and then Procedure_Parameters_At'Result.First_Procedure_Parameter = State.First_Procedure_Parameter
             and then Procedure_Parameters_At'Result.Pure = State.Pure)),
         Static => Procedure_Parameters_At'Result = Procedure_Parameters_Model (Text, State, Arguments));
   function Procedure_Parameters_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State is
      Current : Parser_State := State;
   begin
      loop
         pragma Loop_Invariant (Valid_State (Text, Current));
         pragma Loop_Invariant (Current.Position >= State.Position);
         pragma Loop_Invariant (Current.Procedures.Count = State.Procedures.Count);
         pragma Loop_Invariant (Current.Functions = State.Functions);
         pragma Loop_Invariant (Current.Procedures.Parameter_Count >= State.Procedures.Parameter_Count);
         pragma Loop_Invariant (Current.First_Procedure_Parameter = State.First_Procedure_Parameter);
         pragma Loop_Invariant (Current.Pure = State.Pure);
         pragma Loop_Invariant (Static => Procedure_Parameters_Model (Text, State, Arguments) =
           Procedure_Parameters_Model (Text, Current, Arguments));
         pragma Loop_Variant (Increases => Current.Position);
         declare Next : constant Procedure_Parameter_Step_Result := Procedure_Parameter_Step (Text, Current, Arguments);
         begin
            if Next.State.Position = 0 then return Invalid_State; end if;
            if Next.Closed then return Next.State; end if;
            Current := Next.State;
         end;
      end loop;
   end Procedure_Parameters_At;
   function Append_Procedure_Parameter
     (Frame : Parser_State; Parameter : Procedures.Formal) return Parser_State is
     (if Parameter.Type_Id /= 0 then
        (if Parameter.Mode /= Procedures.Input then Invalid_State
         else Append_Array_Parameter (Frame, Parameter.First, Parameter.After, Parameter.Type_Id))
      elsif Parameter.Kind = Functions.Integer_Kind then
        (if Frame.Scalar_Names.Count = Scalar_Expressions.Max_Bindings then Invalid_State
         else (Frame with delta Scalar_Names => Scalar_Expressions.Append
           (Frame.Scalar_Names, (First => Parameter.First, After => Parameter.After,
             Bounds => Parameter.Bounds, Static => False, Declared_Bounds => Parameter.Bounds,
             Mutable => Parameter.Mode /= Procedures.Input,
             Qualifier_First => 0, Qualifier_After => 0))))
      else (if Frame.Boolean_Names.Count = Max_Boolean_Bindings then Invalid_State
       else (Frame with delta Boolean_Names =>
         (Count => Frame.Boolean_Names.Count + 1,
          Items => (Frame.Boolean_Names.Items with delta Frame.Boolean_Names.Count + 1 =>
            (Parameter.First, Parameter.After, Parameter.Mode /= Procedures.Input, 0, 0, False, False))))))
     with Global => null;
   subtype Procedure_Parameter_Cursor is Positive range 1 .. Procedures.Max_Formals + 1;
   function Procedure_Input_Frame_Model
     (Frame : Parser_State; Index : Procedure_Parameter_Cursor) return Parser_State
     with Ghost => Static, Global => null,
       Pre => Index <= Frame.Procedures.Parameter_Count + 1,
       Subprogram_Variant => (Decreases => Procedures.Max_Formals + 1 - Index);
   function Procedure_Input_Frame_Model
     (Frame : Parser_State; Index : Procedure_Parameter_Cursor) return Parser_State is
     (if Frame.Position = 0 then Invalid_State
      elsif Index > Frame.Procedures.Parameter_Count then Frame
      elsif Frame.Procedures.Parameters (Index).Mode = Procedures.Output then
        Procedure_Input_Frame_Model (Frame, Index + 1)
      else (declare Next : constant Parser_State :=
        Append_Procedure_Parameter (Frame, Frame.Procedures.Parameters (Index));
       begin (if Next.Position = 0 then Invalid_State
              else Procedure_Input_Frame_Model (Next, Index + 1))));
   function Procedure_Input_Frame (Text : String; Frame : Parser_State) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Frame.First_Procedure_Parameter > 0,
       Post => (Runtime => Valid_State (Text, Procedure_Input_Frame'Result)
         and then (Procedure_Input_Frame'Result.Position = 0
           or else (Procedure_Input_Frame'Result.Position = Frame.Position
             and then Procedure_Input_Frame'Result.Functions = Frame.Functions
             and then Procedure_Input_Frame'Result.Procedures = Frame.Procedures
             and then Procedure_Input_Frame'Result.First_Procedure_Parameter = Frame.First_Procedure_Parameter
             and then Procedure_Input_Frame'Result.Scalar_Names.Count >= Frame.Scalar_Names.Count
             and then Procedure_Input_Frame'Result.Boolean_Names.Count >= Frame.Boolean_Names.Count)),
         Static => Procedure_Input_Frame'Result =
           Procedure_Input_Frame_Model (Frame, Frame.First_Procedure_Parameter));
   function Procedure_Input_Frame (Text : String; Frame : Parser_State) return Parser_State is
      Result : Parser_State := Frame;
      Index : Procedure_Parameter_Cursor := Frame.First_Procedure_Parameter;
   begin
      if Frame.Position = 0 then return Invalid_State; end if;
      while Index <= Frame.Procedures.Parameter_Count loop
         pragma Loop_Invariant (Index in Frame.First_Procedure_Parameter .. Frame.Procedures.Parameter_Count + 1);
         pragma Loop_Invariant (Result.Functions = Frame.Functions);
         pragma Loop_Invariant (Result.Procedures = Frame.Procedures);
         pragma Loop_Invariant (Result.First_Procedure_Parameter = Frame.First_Procedure_Parameter);
         pragma Loop_Invariant (Result.Position = Frame.Position);
         pragma Loop_Invariant (Result.Scalar_Names.Count >= Frame.Scalar_Names.Count);
         pragma Loop_Invariant (Result.Boolean_Names.Count >= Frame.Boolean_Names.Count);
         pragma Loop_Invariant (Valid_State (Text, Result));
         pragma Loop_Invariant (Static =>
           Procedure_Input_Frame_Model (Frame, Frame.First_Procedure_Parameter) =
             Procedure_Input_Frame_Model (Result, Index));
         pragma Loop_Variant (Increases => Index);
         if Frame.Procedures.Parameters (Index).Mode /= Procedures.Output then
            Result := Append_Procedure_Parameter (Result, Frame.Procedures.Parameters (Index));
            if Result.Position = 0 then return Invalid_State; end if;
         end if;
         Index := Index + 1;
      end loop;
      return Result;
   end Procedure_Input_Frame;

   --  The fixed read frame contains locals and in/in-out parameters only.
   --  Every output is appended after its actual source assignment succeeds.
   function Procedure_Prefix_Step
     (Text : String; Read_Frame, Frame : Parser_State; Parameter : Procedures.Formal;
      Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog)
      return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, Read_Frame) and then Valid_State (Text, Frame)
         and then Declaration_Count <= Read_Frame.Scalar_Names.Count
         and then Parameter.First > 0
         and then Valid_Name_State (Text, Parameter.First, Parameter.After)
         and then not Scalars.Is_Empty (Parameter.Bounds),
       Post => Valid_State (Text, Procedure_Prefix_Step'Result)
         and then (Procedure_Prefix_Step'Result.Position = 0
           or else (Procedure_Prefix_Step'Result.Position > Frame.Position
             and then Procedure_Prefix_Step'Result.Functions = Frame.Functions
             and then Procedure_Prefix_Step'Result.Procedures = Frame.Procedures
             and then Procedure_Prefix_Step'Result.First_Procedure_Parameter = Frame.First_Procedure_Parameter
             and then Procedure_Prefix_Step'Result.Scalar_Names.Count >= Frame.Scalar_Names.Count));
   function Procedure_Prefix_Step
     (Text : String; Read_Frame, Frame : Parser_State; Parameter : Procedures.Formal;
      Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog)
      return Parser_State is
      First : constant Literal_Position := Skip_At (Text, Frame.Position);
      After : constant Literal_Position := Name_After (Text, First);
      Context : constant Body_Context :=
        (Context_Of ((Read_Frame, False, False)) with delta Declaration_Count => Declaration_Count);
      Value : constant Input_Result := Read_Function_Input
        (Text, Context, Take_Token (Text, After, Assignment), Initial_Flow (Context), Catalog,
         Input_Formal (Parameter), Ordinary_Input, Array_Bindings.Empty_Values);
      Following : constant Literal_Position := Take_Token (Text, Value.After, Semicolon);
   begin
      if First = 0 or else After <= First
        or else not Equal_Name (Text, First, After, Parameter.First, Parameter.After)
        or else Value.After = 0 or else Following <= Frame.Position
      then return Invalid_State; end if;
      return Append_Procedure_Parameter ((Frame with delta Position => Following), Parameter);
   end Procedure_Prefix_Step;

   function Procedure_Prefix_Model
     (Text : String; Read_Frame, Frame : Parser_State; Index : Procedure_Parameter_Cursor;
      Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog)
      return Parser_State
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, Read_Frame) and then Valid_State (Text, Frame)
         and then Declaration_Count <= Read_Frame.Scalar_Names.Count
         and then Index <= Frame.Procedures.Parameter_Count + 1,
       Post => Valid_State (Text, Procedure_Prefix_Model'Result)
         and then (Procedure_Prefix_Model'Result.Position = 0
           or else (Procedure_Prefix_Model'Result.Position >= Frame.Position
             and then Procedure_Prefix_Model'Result.Functions = Frame.Functions
             and then Procedure_Prefix_Model'Result.Procedures = Frame.Procedures
             and then Procedure_Prefix_Model'Result.Scalar_Names.Count >= Frame.Scalar_Names.Count)),
       Subprogram_Variant => (Decreases => Procedures.Max_Formals + 1 - Index);
   function Procedure_Prefix_Model
     (Text : String; Read_Frame, Frame : Parser_State; Index : Procedure_Parameter_Cursor;
      Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog)
      return Parser_State is
     (if Frame.Position = 0 then Invalid_State
      elsif Index > Frame.Procedures.Parameter_Count then Frame
      elsif Frame.Procedures.Parameters (Index).Mode /= Procedures.Output then
        Procedure_Prefix_Model (Text, Read_Frame, Frame, Index + 1, Declaration_Count, Catalog)
      else (declare Next : constant Parser_State := Procedure_Prefix_Step
        (Text, Read_Frame, Frame, Frame.Procedures.Parameters (Index), Declaration_Count, Catalog);
       begin (if Next.Position = 0 then Invalid_State
              else Procedure_Prefix_Model (Text, Read_Frame, Next, Index + 1, Declaration_Count, Catalog))));
   function Procedure_Prefix
     (Text : String; Frame : Parser_State; Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, Frame) and then Frame.First_Procedure_Parameter > 0
         and then Declaration_Count <= Frame.Scalar_Names.Count,
       Post => (Runtime => Valid_State (Text, Procedure_Prefix'Result)
         and then (Procedure_Prefix'Result.Position = 0
           or else (Procedure_Prefix'Result.Position >= Frame.Position
             and then Procedure_Prefix'Result.Functions = Frame.Functions
             and then Procedure_Prefix'Result.Procedures = Frame.Procedures
             and then Procedure_Prefix'Result.Scalar_Names.Count >= Frame.Scalar_Names.Count)),
         Static => Procedure_Prefix'Result =
           Procedure_Prefix_Model (Text, Frame, Frame, Frame.First_Procedure_Parameter, Declaration_Count, Catalog));
   function Procedure_Prefix
     (Text : String; Frame : Parser_State; Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog) return Parser_State is
      Result : Parser_State := Frame;
      Index : Procedure_Parameter_Cursor := Frame.First_Procedure_Parameter;
   begin
      if Frame.Position = 0 then return Invalid_State; end if;
      while Index <= Frame.Procedures.Parameter_Count loop
         pragma Loop_Invariant (Index in Frame.First_Procedure_Parameter .. Frame.Procedures.Parameter_Count + 1);
         pragma Loop_Invariant (Valid_State (Text, Result));
         pragma Loop_Invariant (Result.Position >= Frame.Position);
         pragma Loop_Invariant (Result.Functions = Frame.Functions);
         pragma Loop_Invariant (Result.Procedures = Frame.Procedures);
         pragma Loop_Invariant (Result.Scalar_Names.Count >= Frame.Scalar_Names.Count);
         pragma Loop_Invariant (Static =>
           Procedure_Prefix_Model (Text, Frame, Frame, Frame.First_Procedure_Parameter, Declaration_Count, Catalog) =
             Procedure_Prefix_Model (Text, Frame, Result, Index, Declaration_Count, Catalog));
         pragma Loop_Variant (Increases => Index);
         if Frame.Procedures.Parameters (Index).Mode = Procedures.Output then
            Result := Procedure_Prefix_Step
              (Text, Frame, Result, Frame.Procedures.Parameters (Index), Declaration_Count, Catalog);
            if Result.Position = 0 then return Invalid_State; end if;
         end if;
         Index := Index + 1;
      end loop;
      return Result;
   end Procedure_Prefix;

   function Function_Result_At
     (Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;
      Result_Type : Function_Type_Result; Catalog : Function_Catalog) return Input_Result is
     (Read_Function_Input (Text, Context, Position, Facts, Catalog,
       (0, 0, Result_Type.Kind, Result_Type.Bounds, 0), Ordinary_Input, Array_Bindings.Empty_Values))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog),
       Post => (Runtime => (if Function_Result_At'Result.After = 0 then Function_Result_At'Result = Invalid_Input
         else Function_Result_At'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, No_Watched_Object,
           Function_Result_At'Result.After, Function_Result_At'Result.Reads));

   function Expression_Body
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Result_Type : Function_Type_Result; Catalog : Function_Catalog) return Input_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)
         and then Valid_Function_Catalog (Text, Catalog),
       Post => (Runtime => (if Expression_Body'Result.After = 0 then Expression_Body'Result = Invalid_Input
         else Expression_Body'Result.After in Position + 1 .. Text'Last + 1),
         Static => Valid_Result_Reads (Catalog, No_Watched_Object, Expression_Body'Result.After, Expression_Body'Result.Reads));
   function Expression_Body
     (Text : String; Context : Body_Context; Position : Literal_Position;
      Result_Type : Function_Type_Result; Catalog : Function_Catalog) return Input_Result is
      Start : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis);
   begin
      if Start = 0 then return Invalid_Input; end if;
      declare
         Value : constant Input_Result := Function_Result_At
           (Text, Context, Start, Initial_Flow (Context), Result_Type, Catalog);
         Following : constant Literal_Position := Take_Token
           (Text, Take_Token (Text, Value.After, Right_Parenthesis), Semicolon);
      begin
         return (if Following = 0 then Invalid_Input else (Following, Value.Reads));
      end;
   end Expression_Body;

   function Function_Return
     (Text : String; Context : Body_Context; Scan : Body_Scan;
      Result_Type : Function_Type_Result; Catalog : Function_Catalog) return Input_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Function_Catalog (Text, Catalog) and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),
       Post => Function_Return'Result.After = 0
         or else Function_Return'Result.After in Scan.Position + 1 .. Text'Last + 1;
   function Function_Return
     (Text : String; Context : Body_Context; Scan : Body_Scan;
      Result_Type : Function_Type_Result; Catalog : Function_Catalog) return Input_Result is
      Start : constant Literal_Position := Take_Token (Text, Scan.Position, Return_Keyword);
   begin
      if Start = 0 then return Invalid_Input; end if;
      return Function_Result_At (Text, Context, Start, Scan.Facts, Result_Type, Catalog);
   end Function_Return;
   procedure Lemma_Function_Metadata_Append
     (Text : String; Environment : Functions.Metadata; Item : Functions.Signature)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Functions.Valid_Metadata (Text, Environment)
         and then Environment.Count < Functions.Max_Functions
         and then Item.First > 0
         and then Valid_Name_State (Text, Item.First, Item.After)
         and then Item.Count > 0 and then Item.Formal_First > 0
         and then Item.Formal_First <= Environment.Parameter_Count
         and then Item.Count <= Environment.Parameter_Count - Item.Formal_First + 1
         and then not Scalars.Is_Empty (Item.Result_Bounds),
       Post => Functions.Valid_Metadata (Text, Functions.Append (Environment, Item))
   is
   begin
      null;
   end Lemma_Function_Metadata_Append;

   procedure Lemma_Procedure_Metadata_Append
     (Text : String; Environment : Procedures.Metadata; Item : Procedures.Signature)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Procedures.Valid_Metadata (Text, Environment)
         and then Environment.Count < Procedures.Max_Procedures
         and then Item.First > 0
         and then Valid_Name_State (Text, Item.First, Item.After)
         and then (if Item.Count = 0 then Item.Formal_First = 0
           else Item.Formal_First in 1 .. Environment.Parameter_Count
             and then Item.Count <= Environment.Parameter_Count - Item.Formal_First + 1),
       Post => Procedures.Valid_Metadata (Text, Procedures.Append (Environment, Item))
   is
   begin
      null;
   end Lemma_Procedure_Metadata_Append;

   function Function_Body_At
     (Text : String; Outer : Parser_State; Frame : Parser_State;
      First, After : Literal_Position; Result_Type : Function_Type_Result;
      Arguments : Boolean) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Outer) and then Valid_State (Text, Frame)
         and then Outer.Functions.Parameter_Count <= Frame.Functions.Parameter_Count
         and then Frame.First_Parameter > 0
         and then Frame.First_Parameter <= Frame.Functions.Parameter_Count
         and then Frame.Functions.Count < Functions.Max_Functions
         and then Valid_Name_State (Text, First, After) and then First > 0
         and then not Scalars.Is_Empty (Result_Type.Bounds),
       Post => Valid_State (Text, Function_Body_At'Result)
         and then (Function_Body_At'Result.Position = 0
           or else Function_Body_At'Result.Position > Outer.Position);
   function Function_Body_At
     (Text : String; Outer : Parser_State; Frame : Parser_State;
      First, After : Literal_Position; Result_Type : Function_Type_Result;
      Arguments : Boolean) return Parser_State is
      Catalog : constant Function_Catalog := Local_Catalog (Frame, Procedure_Body => False);
      Expression_Form : constant Boolean := Take_Token (Text, Frame.Position, Left_Parenthesis) /= 0;
      Locals : constant Parser_State :=
        (if Expression_Form then Frame else Function_Locals (Text, Frame, Arguments, Catalog));
      Following : Literal_Position;
      Assigned : Boolean := False;
   begin
      Lemma_Function_Metadata_Append
        (Text, Frame.Functions,
         (First, After, Frame.First_Parameter,
          Frame.Functions.Parameter_Count - Frame.First_Parameter + 1,
          Result_Type.Kind, Result_Type.Bounds));
      if Locals.Position = 0 then return Invalid_State; end if;
      declare Bound : constant Parser_State := Parameter_Frame (Text, Locals);
      begin
         if Bound.Position = 0 then return Invalid_State; end if;
         declare
            Context : constant Body_Context :=
              (Context_Of ((Bound, False, False)) with delta Declaration_Count => Locals.Scalar_Names.Count);
         begin
            if Expression_Form then
               Following := Expression_Body (Text, Context, Bound.Position, Result_Type, Catalog).After;
            else
               declare
                  Start : constant Parser_State :=
                    (Bound with delta Position => Take_Token (Text, Bound.Position, Begin_Keyword));
                  Body_Result : constant Body_Scan := Body_Tail
                    (Text, Context, Body_Of ((Start, False, False)), Return_Only, Catalog, Procedures.Empty_Metadata);
                  Value : constant Input_Result := Function_Return (Text, Context, Body_Result, Result_Type, Catalog);
                  End_First : constant Literal_Position := Skip_At (Text,
                    Take_Token (Text, Take_Token (Text, Value.After, Semicolon), End_Keyword));
                  End_After : constant Literal_Position := Name_After (Text, End_First);
               begin
                  if Body_Result.Position = 0 or else Value.After = 0 or else End_First = 0 or else End_After <= End_First
                    or else not Equal_Name (Text, First, After, End_First, End_After)
                  then return Invalid_State; end if;
                  Following := Take_Token (Text, End_After, Semicolon);
                  Assigned := Body_Result.Assigned;
               end;
            end if;
            if Following <= Outer.Position then return Invalid_State; end if;
            return (Outer with delta Position => Following,
              Functions => Functions.Append (Frame.Functions,
                (First, After, Frame.First_Parameter,
                 Frame.Functions.Parameter_Count - Frame.First_Parameter + 1,
                 Result_Type.Kind, Result_Type.Bounds)),
              Hiding => Hide_Name (Text, Outer.Hiding, First, After),
              Assigned_In_Functions => Outer.Assigned_In_Functions or Assigned,
              Subtype_Names => (Outer.Subtype_Names with delta Hidden_Calls =>
                (for Operation in Names.Operation_Kind =>
                  Outer.Subtype_Names.Hidden_Calls (Operation) or else
                    Name_Is (Text, First, After,
                      (case Operation is
                        when Names.Output_Call => "put_line",
                        when Names.Partial_Output_Call => "put",
                        when Names.Argument_Call => "first_or_default",
                        when Names.Validity_Call => "input_is_valid",
                        when Names.Reject_Call => "reject")))));
         end;
      end;
   end Function_Body_At;
   function Function_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State is
      Start : constant Literal_Position := Take_Token (Text, State.Position, Function_Keyword);
      First : constant Literal_Position := Skip_At (Text, Start);
      After : constant Literal_Position := Name_After (Text, First);
      Open : constant Literal_Position := Take_Token (Text, After, Left_Parenthesis);
   begin
      if Start = 0 or else Open = 0 or else State.Pure
        or else not New_Name_Allowed (Text, State, First, After, Arguments)
        or else State.Functions.Count = Functions.Max_Functions
        or else State.Functions.Parameter_Count = Functions.Max_Formals
      then return Invalid_State; end if;
      declare
         Initial : constant Parser_State :=
           (Initial_State with delta Position => Open, Pure => True,
            Context_First => State.Context_First, Package_First => State.Package_First,
            Package_After => State.Package_After,
            Array_Names => (Array_Bindings.Empty_Environment with delta Names =>
              (Array_Bindings.Empty_Metadata with delta Types => State.Array_Names.Names.Types)),
            Subtype_Names => State.Subtype_Names, Functions => State.Functions, Procedures => State.Procedures,
            Hiding => Hide_Name (Text, Hidden_Outer (Text, State), First, After),
            First_Parameter => State.Functions.Parameter_Count + 1);
         Header : constant Parser_State := Parameters_At (Text, Initial, Arguments);
      begin
         if Header.Position = 0 then return Invalid_State; end if;
         declare
            Result_Type : constant Function_Type_Result := Function_Type_At
              (Text, Header, Take_Token (Text, Header.Position, Return_Keyword));
            Body_Start : constant Literal_Position := Take_Token (Text, Result_Type.After, Is_Keyword);
         begin
            if Result_Type.After = 0 or else Body_Start = 0 then return Invalid_State; end if;
            return Function_Body_At (Text, State, (Header with delta Position => Body_Start),
                                     First, After, Result_Type, Arguments);
         end;
      end;
   end Function_Declaration_At;

   function Procedure_Body_At
     (Text : String; Outer, Frame : Parser_State;
      First, After : Literal_Position; Arguments : Boolean) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Outer) and then Valid_State (Text, Frame)
         and then Outer.Procedures.Parameter_Count <= Frame.Procedures.Parameter_Count
         and then Frame.First_Procedure_Parameter <= Frame.Procedures.Parameter_Count
         and then Frame.Procedures.Count < Procedures.Max_Procedures
         and then Valid_Name_State (Text, First, After) and then First > 0,
       Post => Valid_State (Text, Procedure_Body_At'Result)
         and then (Procedure_Body_At'Result.Position = 0
           or else Procedure_Body_At'Result.Position > Outer.Position);
   function Procedure_Body_At
     (Text : String; Outer, Frame : Parser_State;
      First, After : Literal_Position; Arguments : Boolean) return Parser_State is
      Catalog : constant Function_Catalog := Local_Catalog (Frame, Procedure_Body => True);
      Locals : constant Parser_State := Function_Locals (Text, Frame, Arguments, Catalog);
      Count : constant Procedures.Formal_Count :=
        (if Frame.First_Procedure_Parameter = 0 then 0
         else Frame.Procedures.Parameter_Count - Frame.First_Procedure_Parameter + 1);
   begin
      if Locals.Position = 0 then return Invalid_State; end if;
      declare Bound : constant Parser_State :=
        (if Count = 0 then Locals else Procedure_Input_Frame (Text, Locals));
      begin
         if Bound.Position = 0 then return Invalid_State; end if;
         declare
            Start : constant Parser_State :=
              (Bound with delta Position => Take_Token (Text, Bound.Position, Begin_Keyword));
            Ready : constant Parser_State :=
              (if Count = 0 then Start
               else Procedure_Prefix (Text, Start, Locals.Scalar_Names.Count, Catalog));
         begin
            if Ready.Position = 0 then return Invalid_State; end if;
            declare
               Context : constant Body_Context := (Context_Of ((Ready, False, False), Procedure_Effects => True)
                 with delta Declaration_Count => Locals.Scalar_Names.Count);
               Initialized : constant Boolean := Ready.Position > Start.Position;
               Scan : constant Body_Scan := Body_Of ((Ready, Initialized, False), Procedure_Effects => True);
               Body_Result : constant Body_Scan :=
                 (if Initialized then Body_Tail
                    (Text, Context, Scan, End_Only, Catalog, Frame.Procedures)
                  else Read_Body
                    (Text, Context, Scan, End_Only, Catalog, Frame.Procedures));
               End_First : constant Literal_Position := Skip_At (Text,
                 Take_Token (Text, Body_Result.Position, End_Keyword));
               End_After : constant Literal_Position := Name_After (Text, End_First);
               Following : constant Literal_Position := Take_Token (Text, End_After, Semicolon);
            begin
               if Body_Result.Position = 0 or else End_First = 0 or else End_After <= End_First
                 or else not Equal_Name (Text, First, After, End_First, End_After)
                 or else Following <= Outer.Position
               then return Invalid_State; end if;
               Lemma_Procedure_Metadata_Append
                 (Text, Frame.Procedures,
                  (First, After, Frame.First_Procedure_Parameter, Count, Completed_Effects (Body_Result)));
               return (Outer with delta Position => Following,
                 Procedures => Procedures.Append (Frame.Procedures,
                   (First, After, Frame.First_Procedure_Parameter, Count, Completed_Effects (Body_Result))),
                 Hiding => Hide_Name (Text, Outer.Hiding, First, After),
                 Assigned_In_Functions => Outer.Assigned_In_Functions or Body_Result.Assigned,
                 Subtype_Names => (Outer.Subtype_Names with delta Hidden_Calls =>
                   (for Operation in Names.Operation_Kind =>
                     Outer.Subtype_Names.Hidden_Calls (Operation) or else
                       Name_Is (Text, First, After,
                         (case Operation is
                           when Names.Output_Call => "put_line",
                           when Names.Partial_Output_Call => "put",
                           when Names.Argument_Call => "first_or_default",
                           when Names.Validity_Call => "input_is_valid",
                           when Names.Reject_Call => "reject")))));
            end;
         end;
      end;
   end Procedure_Body_At;
   function Procedure_Declaration_At
     (Text : String; State : Parser_State; Arguments : Boolean) return Parser_State is
      Start : constant Literal_Position := Take_Token (Text, State.Position, Procedure_Keyword);
      First : constant Literal_Position := Skip_At (Text, Start);
      After : constant Literal_Position := Name_After (Text, First);
      Open : constant Literal_Position := Take_Token (Text, After, Left_Parenthesis);
   begin
      if Start = 0 or else State.Pure
        or else not New_Name_Allowed (Text, State, First, After, Arguments)
        or else State.Procedures.Count = Procedures.Max_Procedures
        or else (Open /= 0 and then State.Procedures.Parameter_Count = Procedures.Max_Formals)
      then return Invalid_State; end if;
      declare
         Initial : constant Parser_State :=
           (Initial_State with delta Position => (if Open = 0 then After else Open), Pure => True,
            Context_First => State.Context_First, Package_First => State.Package_First,
            Package_After => State.Package_After,
            Array_Names => (Array_Bindings.Empty_Environment with delta Names =>
              (Array_Bindings.Empty_Metadata with delta Types => State.Array_Names.Names.Types)),
            Subtype_Names => State.Subtype_Names, Functions => State.Functions,
            Procedures => State.Procedures,
            Hiding => Hide_Name (Text, Hidden_Outer (Text, State), First, After),
            First_Procedure_Parameter => (if Open = 0 then 0 else State.Procedures.Parameter_Count + 1));
         Header : constant Parser_State :=
           (if Open = 0 then Initial else Procedure_Parameters_At (Text, Initial, Arguments));
      begin
         if Header.Position = 0 then return Invalid_State; end if;
         declare Body_Start : constant Literal_Position := Take_Token (Text, Header.Position, Is_Keyword);
         begin
            if Body_Start = 0 then return Invalid_State; end if;
            return Procedure_Body_At (Text, State, (Header with delta Position => Body_Start),
                                      First, After, Arguments);
         end;
      end;
   end Procedure_Declaration_At;

   function Read_Statements
     (Text : String; Scan : Scan_Result; Stop : Token_Kind) return Scan_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Scan.State) and then Stop in Else_Keyword | End_Keyword,
       Post => Valid_State (Text, Read_Statements'Result.State);
   function Read_Statements
     (Text : String; Scan : Scan_Result; Stop : Token_Kind) return Scan_Result is
      Context : constant Body_Context := Context_Of (Scan);
      Result : constant Body_Scan (Scan.State.Scalar_Names.Count) := Read_Body
        (Text, Context, Body_Of (Scan), (if Stop = Else_Keyword then Else_Only else End_Only), Main_Catalog (Scan.State), Scan.State.Procedures);
   begin
      return (if Result.Position = 0 or else Result.Output_On_Invalid or else not Paths.Completed (Result.Facts.Path)
        or else (Context.Dynamic_First = 0 and then Names.Requires_Arguments (Result.Called_Uses))
              then Invalid_Scan else Expand_Body (Context, Result, Scan.State));
   end Read_Statements;

   function Scan_Step
     (Text : String; Form : Form_Kind; Token : Token_Kind; Scan : Scan_Result)
      return Scan_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Scan.State),
       Post => Valid_State (Text, Scan_Step'Result.State);
   function Scan_Step
     (Text : String; Form : Form_Kind; Token : Token_Kind; Scan : Scan_Result)
      return Scan_Result is
     (if Token = Statements then Read_Statements
        (Text, Scan, End_Keyword)
      else (declare Next : constant Parser_State := Step (Text, Form, Token, Scan.State);
            begin (Scan with delta State => Next,
              Assigned => Scan.Assigned or Next.Assigned_In_Functions)));

   subtype Token_Index is Positive range 1 .. 101;
   function Scan_Suffix
     (Text : String; Form : Form_Kind; Next_Token : Token_Index;
      Scan : Scan_Result) return Scan_Result
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Scan.State),
       Post => Valid_State (Text, Scan_Suffix'Result.State),
       Subprogram_Variant => (Increases => Next_Token);
   function Scan_Suffix
     (Text : String; Form : Form_Kind; Next_Token : Token_Index;
      Scan : Scan_Result) return Scan_Result is
     (if Scan.State.Position = 0 then Invalid_Scan
      elsif Next_Token > Tokens (Form)'Last then
        (if Trivia_End (Text, Scan.State.Position) = Text'Last + 1
         then Scan else Invalid_Scan)
      else Scan_Suffix (Text, Form, Next_Token + 1,
        Scan_Step (Text, Form, Tokens (Form) (Next_Token), Scan)));

   function Form_Result (Source : String; Form : Form_Kind) return Scan_Result
     with Ghost => Static, Global => null;
   function Form_Result (Source : String; Form : Form_Kind) return Scan_Result is
     (if Source'Length in 1 .. Max_Source_Length
      and then Allowed_Source (Normalized (Source))
      and then Within_Work_Budget (Normalized (Source))
      then Scan_Suffix (Normalized (Source), Form, 1, Initial_Scan)
      else Invalid_Scan);

   function Function_Model (Source : String) return Functions.Metadata is
     (if Form_Result (Source, Direct_Form).State.Position /= 0 then
        Form_Result (Source, Direct_Form).State.Functions
      elsif Form_Result (Source, Argument_Form).State.Position /= 0 then
        Form_Result (Source, Argument_Form).State.Functions
      else Functions.Empty_Metadata);

   function Procedure_Model (Source : String) return Procedures.Metadata is
     (if Form_Result (Source, Direct_Form).State.Position /= 0 then
        Form_Result (Source, Direct_Form).State.Procedures
      elsif Form_Result (Source, Argument_Form).State.Position /= 0 then
        Form_Result (Source, Argument_Form).State.Procedures
      else Procedures.Empty_Metadata);

   function Selected_Uses (State : Parser_State; Include_Local_Procedures : Boolean)
      return Names.Operation_Set is
     (if Include_Local_Procedures then Procedures.Unit_Uses (State.Direct_Uses, State.Procedures)
      else State.Direct_Uses) with Global => null;

   function Direct_Uses_Model (Source : String; Include_Local_Procedures : Boolean := True)
      return Names.Operation_Set is
     (if Form_Result (Source, Direct_Form).State.Position /= 0 then
        Selected_Uses (Form_Result (Source, Direct_Form).State, Include_Local_Procedures)
      elsif Form_Result (Source, Argument_Form).State.Position /= 0 then
        Selected_Uses (Form_Result (Source, Argument_Form).State, Include_Local_Procedures)
      else Names.No_Operations);

   function Is_Member (Source : String) return Boolean is
     (for some Form in Form_Kind => Form_Result (Source, Form).State.Position /= 0);
   function Has_Arguments (Source : String) return Boolean is
     (for some Form in Form_Kind =>
        Form_Result (Source, Form).State.Position /= 0 and then Is_Argument_Form (Form));
   function Has_Assignment (Source : String) return Boolean is
     (for some Form in Form_Kind => Form_Result (Source, Form).State.Position /= 0
        and then Form_Result (Source, Form).Assigned);
   function Has_Output (Source : String) return Boolean is
     (for some Form in Form_Kind => Form_Result (Source, Form).State.Position /= 0
        and then Form_Result (Source, Form).Output);

   function Read_Form (Source : String; Form : Form_Kind) return Scan_Result
     with Global => null,
       Post => (Static => Read_Form'Result = Form_Result (Source, Form));
   function Read_Form (Source : String; Form : Form_Kind) return Scan_Result is
   begin
      if Source'Length = 0 or else Source'Length > Max_Source_Length then return Invalid_Scan; end if;
      declare
         Text : constant String := Normalized (Source);
         Scan : Scan_Result := Initial_Scan;
         Next_Token : Token_Index := 1;
      begin
         if not Allowed_Source (Text) then return Invalid_Scan; end if;
         if not Within_Work_Budget (Text) then return Invalid_Scan; end if;
         while Next_Token <= Tokens (Form)'Last loop
            pragma Loop_Invariant (Scan.State.Position > 0 and then Valid_State (Text, Scan.State));
            pragma Loop_Invariant (Static => Scan_Suffix (Text, Form, Next_Token, Scan) = Form_Result (Source, Form));
            pragma Loop_Variant (Increases => Next_Token);
            Scan := Scan_Step (Text, Form, Tokens (Form) (Next_Token), Scan);
            pragma Assert (Static =>
              Scan_Suffix (Text, Form, Next_Token + 1, Scan) = Form_Result (Source, Form));
            if Scan.State.Position = 0 then return Invalid_Scan; end if;
            Next_Token := Next_Token + 1;
         end loop;
         return (if Skip_At (Text, Scan.State.Position) > Text'Last then Scan else Invalid_Scan);
      end;
   end Read_Form;

   function Local_Functions (Source : String) return Functions.Metadata is
      Direct : constant Scan_Result := Read_Form (Source, Direct_Form);
   begin
      if Direct.State.Position /= 0 then return Direct.State.Functions; end if;
      declare Argument : constant Scan_Result := Read_Form (Source, Argument_Form);
      begin
         return (if Argument.State.Position /= 0 then Argument.State.Functions
                 else Functions.Empty_Metadata);
      end;
   end Local_Functions;

   function Local_Procedures (Source : String) return Procedures.Metadata is
      Direct : constant Scan_Result := Read_Form (Source, Direct_Form);
   begin
      if Direct.State.Position /= 0 then return Direct.State.Procedures; end if;
      declare Argument : constant Scan_Result := Read_Form (Source, Argument_Form);
      begin
         return (if Argument.State.Position /= 0 then Argument.State.Procedures
                 else Procedures.Empty_Metadata);
      end;
   end Local_Procedures;

   function Direct_Uses (Source : String; Include_Local_Procedures : Boolean := True)
      return Names.Operation_Set is
      Direct : constant Scan_Result := Read_Form (Source, Direct_Form);
   begin
      if Direct.State.Position /= 0 then return Selected_Uses (Direct.State, Include_Local_Procedures); end if;
      declare Argument : constant Scan_Result := Read_Form (Source, Argument_Form);
      begin
         return (if Argument.State.Position /= 0 then Selected_Uses (Argument.State, Include_Local_Procedures)
                 else Names.No_Operations);
      end;
   end Direct_Uses;

   function Accepts (Source : String) return Boolean is
   begin
      for Form in Form_Kind loop
         pragma Loop_Invariant (Static =>
           (for all Previous in Form_Kind'First .. Form =>
             (if Previous /= Form then Form_Result (Source, Previous).State.Position = 0)));
         if Read_Form (Source, Form).State.Position /= 0 then return True; end if;
      end loop;
      return False;
   end Accepts;

   function Uses_Arguments (Source : String) return Boolean is
   begin
      for Form in Form_Kind loop
         pragma Loop_Invariant (Static =>
           (for all Previous in Form_Kind'First .. Form =>
             (if Previous /= Form then Form_Result (Source, Previous).State.Position = 0
               or else not Is_Argument_Form (Previous))));
         if Read_Form (Source, Form).State.Position /= 0 and then Is_Argument_Form (Form)
         then return True; end if;
      end loop;
      return False;
   end Uses_Arguments;

   function Uses_Assignment (Source : String) return Boolean is
   begin
      for Form in Form_Kind loop
         pragma Loop_Invariant (Static =>
           (for all Previous in Form_Kind'First .. Form =>
             (if Previous /= Form then Form_Result (Source, Previous).State.Position = 0
               or else not Form_Result (Source, Previous).Assigned)));
         declare Scan : constant Scan_Result := Read_Form (Source, Form); begin
            if Scan.State.Position /= 0 and then Scan.Assigned then return True; end if;
         end;
      end loop;
      return False;
   end Uses_Assignment;

   function Uses_Output (Source : String) return Boolean is
   begin
      for Form in Form_Kind loop
         pragma Loop_Invariant (Static =>
           (for all Previous in Form_Kind'First .. Form =>
             (if Previous /= Form then Form_Result (Source, Previous).State.Position = 0
               or else not Form_Result (Source, Previous).Output)));
         declare Scan : constant Scan_Result := Read_Form (Source, Form); begin
            if Scan.State.Position /= 0 and then Scan.Output then return True; end if;
         end;
      end loop;
      return False;
   end Uses_Output;

   --  Application parsing keeps byte offsets in the shared pool while every
   --  reader's Text ends at the original compilation unit's own EOF.
   function Package_Word
     (Text : String; Position : Literal_Position; Word : String)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1
         and then Word'First = 1 and then Word'Length in 1 .. 16,
       Post => Package_Word'Result = 0
         or else Package_Word'Result in Position + 1 .. Text'Last + 1
   is
      First : constant Literal_Position := Skip_At (Text, Position);
      After : constant Literal_Position := Name_After (Text, First);
   begin
      return (if First /= 0 and then After > First
        and then Name_Is (Text, First, After, Word) then After else 0);
   end Package_Word;

   function Spark_Pragma_After
     (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => Spark_Pragma_After'Result = 0
         or else Spark_Pragma_After'Result in Position + 1 .. Text'Last + 1
   is
   begin
      return Take_Token (Text, Take_Token (Text, Take_Token (Text, Take_Token
       (Text, Take_Token (Text, Take_Token (Text, Position, Pragma_Keyword),
         SPARK_Mode_Name), Left_Parenthesis), On_Name), Right_Parenthesis), Semicolon);
   end Spark_Pragma_After;

   --  Ada RM A.1 forbids library-unit homographs of Standard declarations.
   --  Include the pinned GNAT implementation-defined numeric types and the
   --  obsolescent ASCII package, as well as language-defined declarations.
   --  Also exclude pinned runtime filename stems: GNAT treats eight as
   --  predefined units, while interfac shadows Interfaces used by the runtime.
   --  These filename restrictions are Silver/toolchain limits, not RM A.1.
   function Package_Name_Allowed
     (Text : String; Name : Packages.Name_Span) return Boolean is
     (Packages.Valid_Name (Text, Name)
      and then not Forbidden_Name (Text, Name.First, Name.After)
      and then not Name_Is (Text, Name.First, Name.After, "main")
      and then not Name_Is (Text, Name.First, Name.After, "ada")
      and then not Name_Is (Text, Name.First, Name.After, "interfaces")
      and then not Name_Is (Text, Name.First, Name.After, "system")
      and then not Name_Is (Text, Name.First, Name.After, "gnat")
      and then not Name_Is (Text, Name.First, Name.After, "calendar")
      and then not Name_Is (Text, Name.First, Name.After, "text_io")
      and then not Name_Is (Text, Name.First, Name.After, "directio")
      and then not Name_Is (Text, Name.First, Name.After, "ioexcept")
      and then not Name_Is (Text, Name.First, Name.After, "machcode")
      and then not Name_Is (Text, Name.First, Name.After, "sequenio")
      and then not Name_Is (Text, Name.First, Name.After, "unchconv")
      and then not Name_Is (Text, Name.First, Name.After, "unchdeal")
      and then not Name_Is (Text, Name.First, Name.After, "interfac")
      and then not Name_Is (Text, Name.First, Name.After, "silver_arguments")
      and then not Name_Is (Text, Name.First, Name.After, "silver_output_libc")
      and then not Name_Is (Text, Name.First, Name.After, "silver_runtime")
      and then not Name_Is (Text, Name.First, Name.After, "boolean")
      and then not Name_Is (Text, Name.First, Name.After, "false")
      and then not Name_Is (Text, Name.First, Name.After, "true")
      and then not Name_Is (Text, Name.First, Name.After, "integer")
      and then not Name_Is (Text, Name.First, Name.After, "natural")
      and then not Name_Is (Text, Name.First, Name.After, "positive")
      and then not Name_Is (Text, Name.First, Name.After, "short_short_integer")
      and then not Name_Is (Text, Name.First, Name.After, "short_integer")
      and then not Name_Is (Text, Name.First, Name.After, "long_integer")
      and then not Name_Is (Text, Name.First, Name.After, "long_long_integer")
      and then not Name_Is (Text, Name.First, Name.After, "long_long_long_integer")
      and then not Name_Is (Text, Name.First, Name.After, "short_float")
      and then not Name_Is (Text, Name.First, Name.After, "float")
      and then not Name_Is (Text, Name.First, Name.After, "long_float")
      and then not Name_Is (Text, Name.First, Name.After, "long_long_float")
      and then not Name_Is (Text, Name.First, Name.After, "character")
      and then not Name_Is (Text, Name.First, Name.After, "wide_character")
      and then not Name_Is (Text, Name.First, Name.After, "wide_wide_character")
      and then not Name_Is (Text, Name.First, Name.After, "string")
      and then not Name_Is (Text, Name.First, Name.After, "wide_string")
      and then not Name_Is (Text, Name.First, Name.After, "wide_wide_string")
      and then not Name_Is (Text, Name.First, Name.After, "duration")
      and then not Name_Is (Text, Name.First, Name.After, "constraint_error")
      and then not Name_Is (Text, Name.First, Name.After, "program_error")
      and then not Name_Is (Text, Name.First, Name.After, "storage_error")
      and then not Name_Is (Text, Name.First, Name.After, "tasking_error")
      and then not Name_Is (Text, Name.First, Name.After, "numeric_error")
      and then not Name_Is (Text, Name.First, Name.After, "ascii"))
     with Global => null;

   function Package_Name_Fresh
     (Text : String; Info : Packages.Metadata; Name : Packages.Name_Span;
      Protected_Member : Boolean := False) return Boolean is
     (Packages.Valid_Name (Text, Name)
      and then not Forbidden_Name (Text, Name.First, Name.After)
      and then not Packages.Same_Name
        (Text, Name, (Info.Name_First, Info.Name_After))
      and then not Packages.Same_Name (Text, Name, Info.Protected_Object)
      and then (Protected_Member or else Packages.Lookup_Export (Text, Info, Name) = 0)
      and then (for all I in 1 .. Info.State_Count =>
        (if (I <= Info.Protected_State_Count) = Protected_Member then
          not Packages.Same_Name (Text, Name, Info.States (I).Name)))
      and then (for all I in 1 .. Info.Routine_Count =>
        (if (I <= Info.Protected_Routine_Count) = Protected_Member then
          not Packages.Same_Name (Text, Name, Info.Routines (I).Spec_Name))))
     with Global => null;

   type Package_Type_Result is record
      Name : Packages.Name_Span := Packages.No_Name;
      After : Literal_Position := 0;
      Kind : Functions.Scalar_Kind := Functions.Integer_Kind;
      Bounds : Scalars.Interval := Scalars.Empty;
      Identity : Packages.Type_Id := Packages.Integer_Type;
   end record;
   Invalid_Package_Type : constant Package_Type_Result := (others => <>);

   function Package_Type_At
     (Text : String; Frame : Parser_State; Info : Packages.Metadata;
      Position : Literal_Position) return Package_Type_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Position <= Text'Last + 1,
       Post => Package_Type_At'Result.After = 0
         or else (Package_Type_At'Result.After in Position + 1 .. Text'Last + 1
           and then Packages.Valid_Name (Text, Package_Type_At'Result.Name)
           and then not Scalars.Is_Empty (Package_Type_At'Result.Bounds))
   is
      First : constant Literal_Position := Skip_At (Text, Position);
      Last : constant Literal_Position := Name_After (Text, First);
      Value : constant Function_Type_Result := Function_Type_At (Text, Frame, Position);
      Export : constant Packages.Export_Count_Type :=
        Packages.Lookup_Export (Text, Info, (First, Last));
   begin
      if not Packages.Valid_Name (Text, (First, Last)) or else Value.After /= Last then
         return Invalid_Package_Type;
      elsif Value.Kind = Functions.Boolean_Kind then
         return ((First, Last), Last, Value.Kind, Scalars.Full, Packages.Boolean_Type);
      elsif Name_Is (Text, First, Last, "integer") then
         return ((First, Last), Last, Value.Kind, Value.Bounds, Packages.Integer_Type);
      elsif Export /= 0 and then Info.Exports (Export).Kind = Packages.Integer_Subtype then
         return ((First, Last), Last, Value.Kind, Value.Bounds, Export + 1);
      else
         return Invalid_Package_Type;
      end if;
   end Package_Type_At;

   type Static_Boolean_Result is record
      After : Literal_Position := 0;
      Value : Boolean := False;
   end record;
   Invalid_Static_Boolean : constant Static_Boolean_Result := (others => <>);

   --  Keep the large body context out of recursive primary stack frames.
   function Static_Boolean_Atom_After
     (Text : String; Frame : Parser_State; Position : Literal_Position) return Literal_Position
     with No_Inline, Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Position <= Text'Last + 1 is
   begin
      return Boolean_Atom_After (Text, Context_Of ((Frame, False, False)), Position);
   end Static_Boolean_Atom_After;

   function Static_Boolean_At
     (Text : String; Frame : Parser_State; Position : Literal_Position) return Static_Boolean_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Position <= Text'Last + 1,
       Post => Static_Boolean_At'Result.After = 0
         or else Static_Boolean_At'Result.After in Position + 1 .. Text'Last + 1,
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 4);

   function Static_Boolean_Primary
     (Text : String; Frame : Parser_State; Position : Literal_Position) return Static_Boolean_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Position <= Text'Last + 1,
       Post => Static_Boolean_Primary'Result.After = 0
         or else Static_Boolean_Primary'Result.After in Position + 1 .. Text'Last + 1,
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 1) is
      Open : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis);
      Reference : constant Scalar_Expressions.Name_Reference :=
        Scalar_Expressions.Read_Reference (Text, Position);
      Found : constant Boolean_Count := Lookup_Boolean
        (Text, Frame.Boolean_Names, Reference.First, Reference.After,
         Reference.Qualifier_First, Reference.Qualifier_After);
      Result : Static_Boolean_Result;
   begin
      if Position = 0 then return Invalid_Static_Boolean; end if;
      if Open /= 0 then
         Result := Static_Boolean_At (Text, Frame, Open);
         Result.After := Take_Token (Text, Result.After, Right_Parenthesis);
         return Result;
      elsif Found /= 0 and then Frame.Boolean_Names.Items (Found).Known then
         return (Reference.After, Frame.Boolean_Names.Items (Found).Value);
      elsif Found = 0 and then Reference.Qualifier_First = 0
        and then Reference.First /= 0 and then Reference.After > Reference.First
        and then Static_Boolean_Atom_After (Text, Frame, Position) /= 0 then
         if Name_Is (Text, Reference.First, Reference.After, "true") then
            return (Reference.After, True);
         elsif Name_Is (Text, Reference.First, Reference.After, "false") then
            return (Reference.After, False);
         end if;
      end if;
      return Invalid_Static_Boolean;
   end Static_Boolean_Primary;

   function Static_Boolean_Factor
     (Text : String; Frame : Parser_State; Position : Literal_Position) return Static_Boolean_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Position <= Text'Last + 1,
       Post => Static_Boolean_Factor'Result.After = 0
         or else Static_Boolean_Factor'Result.After in Position + 1 .. Text'Last + 1,
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 2) is
      Negated : constant Literal_Position := Take_Token (Text, Position, Not_Keyword);
      Result : Static_Boolean_Result := Static_Boolean_Primary
        (Text, Frame, (if Negated = 0 then Position else Negated));
   begin
      if Negated /= 0 then Result.Value := not Result.Value; end if;
      return Result;
   end Static_Boolean_Factor;

   function Static_Boolean_Relation
     (Text : String; Frame : Parser_State; Position : Literal_Position) return Static_Boolean_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Position <= Text'Last + 1,
       Post => Static_Boolean_Relation'Result.After = 0
         or else Static_Boolean_Relation'Result.After in Position + 1 .. Text'Last + 1,
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 3) is
      Left : constant Scalar_Expressions.Expression_Result :=
        Read_Integer_Expression (Text, Position, Frame.Scalar_Names, Elaborating => True);
      Compare : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After);
      Right : Scalar_Expressions.Expression_Result;
      Flag_Left, Flag_Right : Static_Boolean_Result;
      Boolean_Compare : Comparison_Result;
   begin
      if Left.After /= 0 and then Compare.After /= 0 then
         Right := Read_Integer_Expression
           (Text, Compare.After, Frame.Scalar_Names, Elaborating => True);
         if Right.After = 0 or else Scalars.Is_Empty (Left.Bounds)
           or else Scalars.Is_Empty (Right.Bounds)
           or else Left.Bounds.Lower /= Left.Bounds.Upper
           or else Right.Bounds.Lower /= Right.Bounds.Upper
         then return Invalid_Static_Boolean; end if;
         return (Right.After, (case Compare.Operator is
           when Paths.Equal => Left.Bounds.Lower = Right.Bounds.Lower,
           when Paths.Unequal => Left.Bounds.Lower /= Right.Bounds.Lower,
           when Paths.Less => Left.Bounds.Lower < Right.Bounds.Lower,
           when Paths.Less_Equal => Left.Bounds.Lower <= Right.Bounds.Lower,
           when Paths.Greater => Left.Bounds.Lower > Right.Bounds.Lower,
           when Paths.Greater_Equal => Left.Bounds.Lower >= Right.Bounds.Lower));
      end if;
      Flag_Left := Static_Boolean_Factor (Text, Frame, Position);
      if Flag_Left.After = 0 then return Invalid_Static_Boolean; end if;
      Boolean_Compare := Scalar_Comparison_At (Text, Flag_Left.After);
      if Boolean_Compare.After = 0 then return Flag_Left; end if;
      if Boolean_Compare.Operator not in Paths.Equal | Paths.Unequal then
         return Invalid_Static_Boolean;
      end if;
      Flag_Right := Static_Boolean_Factor (Text, Frame, Boolean_Compare.After);
      if Flag_Right.After = 0 then return Invalid_Static_Boolean; end if;
      return (Flag_Right.After,
        (Flag_Left.Value = Flag_Right.Value) = (Boolean_Compare.Operator = Paths.Equal));
   end Static_Boolean_Relation;

   function Static_Boolean_At
     (Text : String; Frame : Parser_State; Position : Literal_Position) return Static_Boolean_Result is
      Result : Static_Boolean_Result := Static_Boolean_Relation (Text, Frame, Position);
      Operator, Selected : Chain_Kind;
      Right : Static_Boolean_Result;
   begin
      if Result.After = 0 then return Invalid_Static_Boolean; end if;
      Selected := Chain_Token (Text, Result.After);
      loop
         pragma Loop_Invariant (Result.After in Position + 1 .. Text'Last + 1);
         pragma Loop_Variant (Increases => Result.After);
         Operator := Chain_Token (Text, Result.After);
         if Operator = No_Chain then return Result; end if;
         if Operator /= Selected then return Invalid_Static_Boolean; end if;
         Right := Static_Boolean_Relation (Text, Frame,
           Chain_After (Text, Result.After, Operator));
         if Right.After <= Result.After then return Invalid_Static_Boolean; end if;
         Result.Value := (case Operator is
           when Eager_And | Short_And => Result.Value and Right.Value,
           when Eager_Or | Short_Or => Result.Value or Right.Value,
           when Eager_Xor => Result.Value xor Right.Value,
           when No_Chain => Result.Value);
         Result.After := Right.After;
      end loop;
   end Static_Boolean_At;

   function Outer_Declaration
     (Info : Packages.Metadata; Name : Packages.Name_Span) return Boolean is
     ((for some I in 1 .. Info.Export_Count => Info.Exports (I).Name = Name)
      or else (for some I in 1 .. Info.State_Count => Info.States (I).Name = Name))
     with Global => null;

   --  Removing hidden entries changes frame indices, never declaration identity.
   --  Captures are resolved from the defining spans retained by visible entries.
   function Hide_Outer
     (Text : String; Frame : Parser_State; Info : Packages.Metadata;
      Name : Packages.Name_Span) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Packages.Valid_Name (Text, Name),
       Post => Valid_State (Text, Hide_Outer'Result)
   is
      Result : Parser_State := Frame;
      Scalars_Kept : Scalar_Expressions.Binding_Count := 0;
      Booleans_Kept : Boolean_Count := 0;
      Subtypes_Kept : Subtype_Count := 0;
   begin
      if Forbidden_Name (Text, Name.First, Name.After)
        or else Packages.Same_Name (Text, Name, (Info.Name_First, Info.Name_After))
      then return Invalid_State; end if;
      for I in 1 .. Frame.Scalar_Names.Count loop
         pragma Loop_Invariant (Scalars_Kept < I);
         if Frame.Scalar_Names.Items (I).Qualifier_First = 0 and then Equal_Name
           (Text, Name.First, Name.After, Frame.Scalar_Names.Items (I).First,
            Frame.Scalar_Names.Items (I).After)
         then
            if not Outer_Declaration (Info,
              (Frame.Scalar_Names.Items (I).First, Frame.Scalar_Names.Items (I).After))
            then return Invalid_State; end if;
         else
            Scalars_Kept := Scalars_Kept + 1;
            Result.Scalar_Names.Items (Scalars_Kept) := Frame.Scalar_Names.Items (I);
         end if;
      end loop;
      for I in 1 .. Frame.Boolean_Names.Count loop
         pragma Loop_Invariant (Booleans_Kept < I);
         if Frame.Boolean_Names.Items (I).Qualifier_First = 0 and then Equal_Name
           (Text, Name.First, Name.After, Frame.Boolean_Names.Items (I).First,
            Frame.Boolean_Names.Items (I).After)
         then
            if not Outer_Declaration (Info,
              (Frame.Boolean_Names.Items (I).First, Frame.Boolean_Names.Items (I).After))
            then return Invalid_State; end if;
         else
            Booleans_Kept := Booleans_Kept + 1;
            Result.Boolean_Names.Items (Booleans_Kept) := Frame.Boolean_Names.Items (I);
         end if;
      end loop;
      for I in 1 .. Frame.Subtype_Names.Count loop
         pragma Loop_Invariant (Subtypes_Kept < I);
         if Frame.Subtype_Names.Items (I).Qualifier_First = 0 and then Equal_Name
           (Text, Name.First, Name.After, Frame.Subtype_Names.Items (I).First,
            Frame.Subtype_Names.Items (I).After)
         then
            if not Outer_Declaration (Info,
              (Frame.Subtype_Names.Items (I).First, Frame.Subtype_Names.Items (I).After))
            then return Invalid_State; end if;
         else
            Subtypes_Kept := Subtypes_Kept + 1;
            Result.Subtype_Names.Items (Subtypes_Kept) := Frame.Subtype_Names.Items (I);
         end if;
      end loop;
      Result.Scalar_Names.Count := Scalars_Kept;
      Result.Boolean_Names.Count := Booleans_Kept;
      Result.Subtype_Names.Count := Subtypes_Kept;
      Result.Hiding := Hide_Name (Text, Result.Hiding, Name.First, Name.After);
      if not Valid_State (Text, Result) then return Invalid_State; end if;
      return Result;
   end Hide_Outer;

   type Package_Object_Result is record
      Frame : Parser_State := Invalid_State;
      Name : Packages.Name_Span := Packages.No_Name;
      Mark : Package_Type_Result := Invalid_Package_Type;
      Init_First, Init_After : Literal_Position := 0;
      Initial_Bounds : Scalars.Interval := Scalars.Empty;
      Reads : Packages.State_Set := Packages.Empty_State_Set;
      Constant_Object, Boolean_Value : Boolean := False;
   end record;
   Invalid_Package_Object : constant Package_Object_Result := (others => <>);

   function Package_Object_At
     (Text : String; Frame : Parser_State; Info : Packages.Metadata;
      Local : Boolean := False; Catalog : Function_Catalog := No_Functions;
      Protected_Component : Boolean := False) return Package_Object_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Frame) and then Valid_Function_Catalog (Text, Catalog),
       Post => Valid_State (Text, Package_Object_At'Result.Frame)
         and then Packages.Within (Package_Object_At'Result.Reads, Catalog.Library_Info.State_Count)
         and then (if not Local or else Package_Object_At'Result.Frame.Position = 0 then
           Package_Object_At'Result.Reads = Packages.Empty_State_Set)
         and then Package_Object_At'Result.Init_First <= Text'Last + 1
         and then Package_Object_At'Result.Init_After <= Text'Last + 1
         and then (Package_Object_At'Result.Frame.Position = 0
           or else Package_Object_At'Result.Frame.Position > Frame.Position)
   is
      First : constant Literal_Position := Skip_At (Text, Frame.Position);
      Last : constant Literal_Position := Name_After (Text, First);
      Colon_End : constant Literal_Position := Take_Token (Text, Last, Colon);
      Constant_End : constant Literal_Position := Take_Token (Text, Colon_End, Constant_Keyword);
      Result : Package_Object_Result;
      Constraint : Scalar_Constraint_Result;
      Value : Scalar_Expressions.Expression_Result;
      Flag : Static_Boolean_Result;
      After : Literal_Position;
   begin
      if not Packages.Valid_Name (Text, (First, Last)) or else Colon_End = 0 then
         return Invalid_Package_Object;
      end if;
      Result.Name := (First, Last);
      if Local or else Protected_Component then
         if Protected_Component and then not Package_Name_Fresh (Text, Info, Result.Name, True) then
            return Invalid_Package_Object;
         end if;
         Result.Frame := Hide_Outer (Text, Frame, Info, Result.Name);
      elsif Package_Name_Fresh (Text, Info, Result.Name)
        and then New_Name_Allowed (Text, Frame, First, Last, False)
      then
         Result.Frame := (Frame with delta Hiding => Hide_Name (Text, Frame.Hiding, First, Last));
      else
         return Invalid_Package_Object;
      end if;
      if Result.Frame.Position = 0 then return Invalid_Package_Object; end if;
      Result.Constant_Object := Constant_End /= 0;
      Result.Mark := Package_Type_At (Text, Result.Frame, Info,
        (if Constant_End = 0 then Colon_End else Constant_End));
      if Result.Mark.After = 0 then return Invalid_Package_Object; end if;
      Constraint := (Result.Mark.After, Result.Mark.Bounds);
      if Result.Mark.Kind = Functions.Integer_Kind then
         Constraint := Scalar_Constraint_At
           (Text, Result.Mark.After, Result.Frame.Scalar_Names, Result.Mark.Bounds);
      end if;
      Result.Mark.Bounds := Constraint.Bounds;
      Result.Init_First := Skip_At (Text, Take_Token (Text, Constraint.After, Assignment));
      if Result.Init_First = 0 then return Invalid_Package_Object; end if;
      if Result.Mark.Kind = Functions.Integer_Kind then
         Value := (if Local then Integer_Initializer (Text, Result.Frame, Result.Init_First, First, Last,
           (Catalog with delta Type_Names => Result.Frame.Subtype_Names))
           else Read_Integer_Expression
             (Text, Result.Init_First, Result.Frame.Scalar_Names, First, Last, Elaborating => True));
         if Value.After = 0 or else Scalars.Is_Empty (Value.Bounds)
           or else not Included (Value.Bounds, Constraint.Bounds)
           or else (not Local and then Value.Bounds.Lower /= Value.Bounds.Upper)
           or else Result.Frame.Scalar_Names.Count = Scalar_Expressions.Max_Bindings
         then return Invalid_Package_Object; end if;
         Result.Init_After := Value.After;
         Result.Reads := Value.Reads.State_Reads;
         Result.Frame.Direct_Callees := Packages.Union_Callees (Frame.Direct_Callees, Value.Reads.Direct_Callees);
         Result.Initial_Bounds := Value.Bounds;
         Result.Frame.Scalar_Names := Scalar_Expressions.Append
           (Result.Frame.Scalar_Names,
            (First, Last, Value.Bounds, Constant_End /= 0 and then Value.Static,
             Constraint.Bounds, Constant_End = 0, 0, 0));
      else
         if Local then
            declare
               Context : constant Body_Context := Initialization_Context (Result.Frame, First, Last);
               Value : Condition_Result (Context.Scalar_Names.Count);
            begin
               Read_Condition_Into (Text, Context, Result.Init_First, Initial_Flow (Context), Value,
                 Result.Frame.Array_Names.Values, (Catalog with delta Type_Names => Result.Frame.Subtype_Names));
               After := Value.After;
               Result.Reads := Value.Reads.State_Reads;
               Result.Frame.Direct_Callees := Packages.Union_Callees (Frame.Direct_Callees, Value.Reads.Direct_Callees);
            end;
         else
            After := Boolean_Initializer (Text, Result.Frame, Result.Init_First, First, Last, No_Functions).After;
         end if;
         if After = 0 or else Result.Frame.Boolean_Names.Count = Max_Boolean_Bindings then
            return Invalid_Package_Object;
         end if;
         if not Local then
            Flag := Static_Boolean_At (Text, Result.Frame, Result.Init_First);
            if Flag.After /= After then return Invalid_Package_Object; end if;
            Result.Boolean_Value := Flag.Value;
         end if;
         Result.Init_After := After;
         Result.Initial_Bounds := Scalars.Singleton (if Result.Boolean_Value then 1 else 0);
         Result.Frame.Boolean_Names.Count := Result.Frame.Boolean_Names.Count + 1;
         Result.Frame.Boolean_Names.Items (Result.Frame.Boolean_Names.Count) :=
           (First, Last, Constant_End = 0, 0, 0, not Local, Result.Boolean_Value);
      end if;
      Result.Frame.Position := Take_Token (Text, Result.Init_After, Semicolon);
      if Result.Frame.Position <= Frame.Position then return Invalid_Package_Object; end if;
      return Result;
   end Package_Object_At;

   procedure Append_Package_Formal
     (Frame : in out Parser_State; Name : Packages.Name_Span;
      Mark : Package_Type_Result; Mode : Procedures.Parameter_Mode)
     with Global => null,
       Pre => Name.First > 0 and then Name.After > Name.First,
       Post => Frame.Context_First = Frame'Old.Context_First
         and then Frame.Package_First = Frame'Old.Package_First
         and then Frame.Package_After = Frame'Old.Package_After
         and then Frame.Functions = Frame'Old.Functions
         and then Frame.Procedures = Frame'Old.Procedures
         and then Frame.First_Parameter = Frame'Old.First_Parameter
         and then Frame.First_Procedure_Parameter = Frame'Old.First_Procedure_Parameter
         and then Frame.Names = Frame'Old.Names
         and then Frame.Array_Names = Frame'Old.Array_Names
         and then Frame.Subtype_Names = Frame'Old.Subtype_Names
         and then Frame.Dynamic_First = Frame'Old.Dynamic_First
         and then Frame.Dynamic_After = Frame'Old.Dynamic_After
         and then Frame.Target = Frame'Old.Target
         and then Frame.Pure = Frame'Old.Pure
         and then Frame.Assigned_In_Functions = Frame'Old.Assigned_In_Functions
         and then Frame.Hiding = Frame'Old.Hiding
         and then Frame.Capacity = Frame'Old.Capacity
         and then (if Mark.Kind = Functions.Integer_Kind
           and then Frame'Old.Scalar_Names.Count < Scalar_Expressions.Max_Bindings
         then Frame = (Frame'Old with delta Scalar_Names =>
           Scalar_Expressions.Append
             (Frame'Old.Scalar_Names,
              (Name.First, Name.After, Mark.Bounds, False,
               Mark.Bounds, Mode /= Procedures.Input, 0, 0)))
         elsif Mark.Kind = Functions.Boolean_Kind
           and then Frame'Old.Boolean_Names.Count < Max_Boolean_Bindings
         then Frame = (Frame'Old with delta Boolean_Names =>
           (Count => Frame'Old.Boolean_Names.Count + 1,
            Items => (Frame'Old.Boolean_Names.Items with delta
              Frame'Old.Boolean_Names.Count + 1 =>
                (Name.First, Name.After, Mode /= Procedures.Input,
                 0, 0, False, False))))
         else Frame = (Frame'Old with delta Position => 0))
   is
   begin
      if Mark.Kind = Functions.Integer_Kind then
         if Frame.Scalar_Names.Count = Scalar_Expressions.Max_Bindings then
            Frame.Position := 0;
            return;
         end if;
         Frame.Scalar_Names := Scalar_Expressions.Append
           (Frame.Scalar_Names, (Name.First, Name.After, Mark.Bounds, False,
             Mark.Bounds, Mode /= Procedures.Input, 0, 0));
      elsif Mark.Kind = Functions.Boolean_Kind then
         if Frame.Boolean_Names.Count = Max_Boolean_Bindings then
            Frame.Position := 0;
            return;
         end if;
         Frame.Boolean_Names.Count := Frame.Boolean_Names.Count + 1;
         Frame.Boolean_Names.Items (Frame.Boolean_Names.Count) :=
           (Name.First, Name.After, Mode /= Procedures.Input, 0, 0, False, False);
      else
         Frame.Position := 0;
      end if;
   end Append_Package_Formal;

   --  Procedure-shaped rows describe the action body. The two original
   --  keyword positions distinguish a blocking entry from a procedure.
   function Procedure_Or_Entry (Text : String; Position : Literal_Position)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => Procedure_Or_Entry'Result <= Text'Last + 1
   is
      Next : constant Literal_Position := Take_Token (Text, Position, Procedure_Keyword);
   begin
      return (if Next = 0 then Package_Word (Text, Position, "entry") else Next);
   end Procedure_Or_Entry;

   function Entry_At (Text : String; Position : Literal_Position) return Boolean is
     (Position <= Text'Last + 1 and then Package_Word (Text, Position, "entry") /= 0)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;

   function Barrier_Name (Text : String; Position : Literal_Position)
      return Packages.Name_Span
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length,
       Post => Barrier_Name'Result.After <= Text'Last + 1
   is
      First : constant Literal_Position :=
        (if Position > Text'Last + 1 then 0
         else Skip_At (Text, Package_Word (Text, Position, "when")));
   begin
      return (First, Name_After (Text, First));
   end Barrier_Name;

   --  The outer reader consumes the final "is" or semicolon. A missing
   --  guard leaves a zero cursor, so a later token cannot restart the scan.
   function After_Barrier
     (Text : String; Position : Literal_Position; Item : Packages.Routine; Completing : Boolean)
      return Literal_Position is
     (if Completing and then Entry_At (Text, Item.Body_First)
      then Barrier_Name (Text, Position).After else Position)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1,
       Post => After_Barrier'Result <= Text'Last + 1;

   --  One unified completion index covers both function and procedure bodies.
   --  Each body formal retains the original specification formal's identity.
   procedure Package_Signature_At
     (Text : String; Outer : Parser_State; Info : in out Packages.Metadata;
      Completing : Boolean; Header : out Parser_State; Protected_Member : Boolean := False)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Outer),
       Post => (Runtime => Info.Units = Info.Units'Old
         and then Valid_State (Text, Header)
         and then (Header.Position = 0 or else Header.Position > Outer.Position)
         and then (if Header.Position /= 0 and then not Completing then
           Info.Routine_Count > 0
             and then Info.Routines (Info.Routine_Count).Spec_Name.First > 0
             and then Valid_Name_State (Text,
               Info.Routines (Info.Routine_Count).Spec_Name.First,
               Info.Routines (Info.Routine_Count).Spec_Name.After)),
         Static => Info.Completed = Info.Completed'Old
           and then (if Completing then Info.Routine_Count = Info.Routine_Count'Old))
   is
      Original : constant Literal_Position := Skip_At (Text, Outer.Position);
      Function_End : constant Literal_Position := Take_Token (Text, Outer.Position, Function_Keyword);
      Procedure_End : constant Literal_Position := Procedure_Or_Entry (Text, Outer.Position);
      Name_First : constant Literal_Position := Skip_At
        (Text, (if Function_End /= 0 then Function_End else Procedure_End));
      Name_After : constant Literal_Position := Silver_Output_Profile.Name_After (Text, Name_First);
      Item : Packages.Routine;
      Routine_Id : Packages.Routine_Count_Type;
      Formal_Count : Packages.Formal_Count_Type := 0;
      Formal_Start : Packages.Formal_Count_Type := 0;
      Open, First, Last, Next, Mode_End : Literal_Position;
      Mode : Procedures.Parameter_Mode;
      Mark : Package_Type_Result;
      Parameter : Packages.Formal;
      Slot : Packages.Formal_Count_Type;
      Before : Literal_Position;
   begin
      Header := Invalid_State;
      if Original = 0 or else (Function_End = 0 and then Procedure_End = 0)
        or else Name_First = 0 or else Name_After <= Name_First
      then return; end if;
      if Completing then
         if Info.Completed >= Info.Routine_Count then return; end if;
         Routine_Id := Info.Completed + 1;
         Item := Info.Routines (Routine_Id);
         if Item.Count > 0 and then
           (Item.Formal_First = 0 or else Item.Formal_First > Info.Parameter_Count
            or else Item.Count > Info.Parameter_Count - Item.Formal_First + 1)
         then return; end if;
         if not Packages.Same_Name (Text, Item.Spec_Name, (Name_First, Name_After))
           or else (Item.Kind = Packages.Function_Routine) /= (Function_End /= 0)
         then return; end if;
         Formal_Start := Item.Formal_First;
         Item.Body_Name := (Name_First, Name_After);
         Item.Body_First := Original;
      else
         if Info.Routine_Count = Packages.Max_Routines
           or else not Package_Name_Fresh (Text, Info, (Name_First, Name_After), Protected_Member)
         then return; end if;
         Routine_Id := Info.Routine_Count + 1;
         Item := (others => <>);
         Item.Kind := (if Function_End /= 0 then Packages.Function_Routine else Packages.Procedure_Routine);
         Item.Spec_Name := (Name_First, Name_After);
         Item.Spec_First := Original;
      end if;
      Header := (Outer with delta Position => Name_After, Pure => True,
        Hiding => Hide_Name (Text, Outer.Hiding, Name_First, Name_After));
      Open := Take_Token (Text, Header.Position, Left_Parenthesis);
      if Open /= 0 then
         Header.Position := Open;
         loop
            pragma Loop_Invariant (Info.Units = Info'Loop_Entry.Units);
            pragma Loop_Invariant (Static => Info.Completed = Info'Loop_Entry.Completed
              and then Info.Routine_Count = Info'Loop_Entry.Routine_Count);
            pragma Loop_Invariant (Valid_State (Text, Header));
            pragma Loop_Invariant (Header.Position > 0);
            pragma Loop_Invariant (Formal_Count <= Info.Parameter_Count);
            pragma Loop_Invariant
              (if Formal_Count > 0 then Formal_Start > 0
                 and then Formal_Start <= Info.Parameter_Count
                 and then Formal_Count <= Info.Parameter_Count - Formal_Start + 1);
            pragma Loop_Invariant
              (if Completing then Formal_Start = Item.Formal_First
                 and then Formal_Count <= Item.Count
                 and then Info.Parameter_Count = Info'Loop_Entry.Parameter_Count);
            pragma Loop_Variant (Increases => Header.Position);
            Before := Header.Position;
            First := Skip_At (Text, Header.Position);
            Last := Silver_Output_Profile.Name_After (Text, First);
            if not Packages.Valid_Name (Text, (First, Last)) then Header := Invalid_State; return; end if;
            if Completing then
               if Formal_Count >= Item.Count then Header := Invalid_State; return; end if;
               Slot := Formal_Start + Formal_Count;
            else
               if Info.Parameter_Count = Packages.Max_Formals then Header := Invalid_State; return; end if;
               Slot := Info.Parameter_Count + 1;
               if Formal_Count = 0 then Formal_Start := Slot; end if;
            end if;
            if Formal_Count > 0 and then
              (for some I in Formal_Start .. Formal_Start + Formal_Count - 1 =>
                Packages.Same_Name (Text, (First, Last),
                  (if Completing then Info.Parameters (I).Body_Name else Info.Parameters (I).Spec_Name)))
            then Header := Invalid_State; return; end if;
            Header := Hide_Outer (Text, Header, Info, (First, Last));
            pragma Assert
              (Array_Bindings.Valid_Environment (Text, Header.Array_Names));
            pragma Assert (Functions.Valid_Metadata (Text, Header.Functions));
            if Header.Position = 0 then return; end if;
            Next := Take_Token (Text, Last, Colon);
            Mode_End := Take_Token (Text, Next, In_Keyword);
            if Mode_End /= 0 then
               Next := Take_Token (Text, Mode_End, Out_Keyword);
               Mode := (if Next /= 0 then Procedures.Input_Output else Procedures.Input);
               if Next = 0 then Next := Mode_End; end if;
            else
               Next := Take_Token (Text, Next, Out_Keyword);
               Mode := Procedures.Output;
            end if;
            if Next = 0 or else (Item.Kind = Packages.Function_Routine and then Mode /= Procedures.Input) then
               Header := Invalid_State; return;
            end if;
            Mark := Package_Type_At (Text, Header, Info, Next);
            if Mark.After = 0 then Header := Invalid_State; return; end if;
            if Completing then
               Parameter := Info.Parameters (Slot);
               if not Packages.Same_Name (Text, Parameter.Spec_Name, (First, Last))
                 or else Parameter.Mode /= Mode or else Parameter.Kind /= Mark.Kind
                 or else Parameter.Type_Identity /= Mark.Identity
                 or else Parameter.Bounds /= Mark.Bounds
               then Header := Invalid_State; return; end if;
               Parameter.Body_Name := (First, Last);
               Parameter.Body_Type_Name := Mark.Name;
            else
               Parameter := (Spec_Name => (First, Last), Spec_Type_Name => Mark.Name,
                 Kind => Mark.Kind, Bounds => Mark.Bounds, Type_Identity => Mark.Identity,
                 Mode => Mode, others => <>);
               Info.Parameter_Count := Slot;
            end if;
            Info.Parameters (Slot) := Parameter;
            Formal_Count := Formal_Count + 1;
            Header.Position := Mark.After;
            --  Header resolution sees every formal, including out formals.
            Append_Package_Formal (Header, (First, Last), Mark, Mode);
            pragma Assert
              (Array_Bindings.Valid_Environment (Text, Header.Array_Names));
            pragma Assert (Functions.Valid_Metadata (Text, Header.Functions));
            if Header.Position = 0 then return; end if;
            Next := Take_Token (Text, Header.Position, Right_Parenthesis);
            if Next /= 0 then
               Header.Position := Next;
               pragma Assert (Header.Position > 0);
               pragma Assert (Valid_State (Text, Header));
               exit;
            end if;
            Header.Position := Take_Token (Text, Header.Position, Semicolon);
            if Header.Position <= Before then Header := Invalid_State; return; end if;
         end loop;
      end if;
      if Completing and then Formal_Count /= Item.Count then Header := Invalid_State; return; end if;
      if not Completing then
         Item.Count := Formal_Count;
         Item.Formal_First := Formal_Start;
      end if;
      if Item.Kind = Packages.Function_Routine then
         Mark := Package_Type_At (Text, Header, Info,
           Take_Token (Text, Header.Position, Return_Keyword));
         if Mark.After = 0 then Header := Invalid_State; return; end if;
         if Completing then
            if Item.Result_Kind /= Mark.Kind or else Item.Result_Type_Identity /= Mark.Identity
              or else Item.Result_Bounds /= Mark.Bounds
            then Header := Invalid_State; return; end if;
            Item.Body_Result_Name := Mark.Name;
         else
            Item.Result_Kind := Mark.Kind;
            Item.Result_Bounds := Mark.Bounds;
            Item.Result_Type_Identity := Mark.Identity;
            Item.Spec_Result_Name := Mark.Name;
         end if;
         Header.Position := Mark.After;
      end if;
      Header.Position := Take_Token
        (Text, After_Barrier (Text, Header.Position, Item, Completing),
         (if Completing then Is_Keyword else Semicolon));
      if Header.Position <= Outer.Position or else not Valid_State (Text, Header) then
         Header := Invalid_State; return;
      end if;
      if not Completing then
         Item.Spec_After := Header.Position;
         Info.Routine_Count := Routine_Id;
      end if;
      Info.Routines (Routine_Id) := Item;
   end Package_Signature_At;

   function State_Declaration (Object : Package_Object_Result)
      return Packages.State_Declaration is
     (Name => Object.Name, Kind => Object.Mark.Kind, Type_Name => Object.Mark.Name,
      Type_Identity => Object.Mark.Identity, Declared_Bounds => Object.Mark.Bounds,
      Initial_Bounds => Object.Initial_Bounds, Initializer_First => Object.Init_First,
      Initializer_After => Object.Init_After, Boolean_Initial => Object.Boolean_Value)
     with Global => null;

   function Component_Literal
     (Text : String; Hiding : Hidden_Marks; Object : Package_Object_Result) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Object.Init_First <= Text'Last + 1
   is
      First : Literal_Position := Object.Init_First;
   begin
      if First = 0 or else First > Text'Last or else Object.Init_After <= First then
         return False;
      elsif Object.Mark.Kind = Functions.Boolean_Kind then
         return (not Hiding.True_Hidden and then Take_Token (Text, First, True_Name) = Object.Init_After)
           or else (not Hiding.False_Hidden and then Take_Token (Text, First, False_Name) = Object.Init_After);
      end if;
      if Text (First) in '+' | '-' then First := Skip_At (Text, First + 1); end if;
      return Silver_Scalar_Literals.Read_Integer (Text, First).After = Object.Init_After;
   end Component_Literal;

   procedure Protected_Spec_At
     (Text : String; Outer : in out Parser_State; Info : in out Packages.Metadata)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Outer),
       Post => Info.Units = Info.Units'Old and then Valid_State (Text, Outer)
         and then (Outer.Position = 0 or else
           (Outer.Position > Outer.Position'Old and then Info.Protected_Object /= Packages.No_Name
             and then Info.Protected_State_Count = Info.State_Count and then Info.State_Count > 0
             and then Info.Protected_Routine_Count = Info.Routine_Count and then Info.Routine_Count > 0))
   is
      First : constant Literal_Position := Skip_At (Text, Package_Word (Text, Outer.Position, "protected"));
      Last : constant Literal_Position := Name_After (Text, First);
      Name : constant Packages.Name_Span := (First, Last);
      Inner, Next : Parser_State;
      Object : Package_Object_Result;
      Before, End_First, End_After : Literal_Position;
   begin
      if Info.Protected_Object /= Packages.No_Name or else Info.State_Count /= 0
        or else Info.Routine_Count /= 0 or else not Package_Name_Fresh (Text, Info, Name)
      then Outer := Invalid_State; return; end if;
      Info.Protected_Object := Name;
      Outer.Hiding := Hide_Name (Text, Outer.Hiding, First, Last);
      Inner := (Outer with delta Position => Take_Token (Text, Last, Is_Keyword));
      while Inner.Position /= 0 and then Package_Word (Text, Inner.Position, "private") = 0 loop
         pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > Outer.Position);
         pragma Loop_Invariant (Info.Units = Info'Loop_Entry.Units);
         pragma Loop_Variant (Increases => Inner.Position);
         Before := Inner.Position;
         Package_Signature_At (Text, Inner, Info, False, Next, Protected_Member => True);
         if Next.Position <= Before or else Info.Routine_Count = 0 then Outer := Invalid_State; return; end if;
         Info.Protected_Routine_Count := Info.Routine_Count;
         declare Item : constant Packages.Name_Span := Info.Routines (Info.Routine_Count).Spec_Name;
         begin
            if not Packages.Valid_Name (Text, Item) then Outer := Invalid_State; return; end if;
            Inner := Hide_Outer (Text, Inner, Info, Item);
            if Inner.Position = 0 then Outer := Invalid_State; return; end if;
         end;
         Inner.Position := Next.Position;
      end loop;
      Inner.Position := Package_Word (Text, Inner.Position, "private");
      if Info.Routine_Count = 0 or else Inner.Position = 0 then Outer := Invalid_State; return; end if;
      while Take_Token (Text, Inner.Position, End_Keyword) = 0 loop
         pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > Outer.Position);
         pragma Loop_Invariant (Info.Units = Info'Loop_Entry.Units);
         pragma Loop_Variant (Increases => Inner.Position);
         if Info.State_Count = Packages.Max_States then Outer := Invalid_State; return; end if;
         Before := Inner.Position;
         Object := Package_Object_At (Text, Inner, Info, Protected_Component => True);
         if Object.Frame.Position <= Before or else Object.Constant_Object
           or else not Component_Literal (Text, Hidden_Outer (Text, Inner), Object)
         then Outer := Invalid_State; return; end if;
         Info.State_Count := Info.State_Count + 1;
         Info.Protected_State_Count := Info.State_Count;
         Info.States (Info.State_Count) := State_Declaration (Object);
         Inner := Object.Frame;
      end loop;
      End_First := Skip_At (Text, Take_Token (Text, Inner.Position, End_Keyword));
      End_After := Name_After (Text, End_First);
      Info.Protected_Spec_End := (End_First, End_After);
      Before := Take_Token (Text, End_After, Semicolon);
      if Info.Protected_Object /= Name or else not Packages.Same_Name (Text, Name, Info.Protected_Spec_End)
        or else Before <= Outer.Position or else Info.Protected_State_Count = 0
        or else Info.Protected_State_Count /= Info.State_Count or else Info.Protected_Routine_Count = 0
        or else Info.Protected_Routine_Count /= Info.Routine_Count
      then Outer := Invalid_State; else Outer.Position := Before; end if;
   end Protected_Spec_At;

   procedure Package_Spec_At
     (Text : String; Info : in out Packages.Metadata; Exports : out Parser_State)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length,
       Post => Info.Units = Info.Units'Old
         and then Valid_State (Text, Exports)
   is
      First : constant Literal_Position := Skip_At (Text, Package_Word (Text, 1, "package"));
      Last : constant Literal_Position := Name_After (Text, First);
      Next : Parser_State;
      Object : Package_Object_Result;
      Export : Packages.Export_Declaration;
      End_First, End_Last, Following : Literal_Position;
      Before : Literal_Position;
   begin
      Exports := Invalid_State;
      if not Package_Name_Allowed (Text, (First, Last)) then return; end if;
      Info.Name_First := First;
      Info.Name_After := Last;
      Exports := (Initial_State with delta
        Position => Spark_Pragma_After (Text, Take_Token (Text, Last, Is_Keyword)),
        Package_First => First, Package_After => Last);
      if Exports.Position = 0 then return; end if;
      loop
         pragma Loop_Invariant (Info.Units = Info'Loop_Entry.Units);
         pragma Loop_Invariant (Valid_State (Text, Exports));
         pragma Loop_Invariant (Exports.Position > 0);
         pragma Loop_Variant (Increases => Exports.Position);
         Before := Exports.Position;
         exit when Take_Token (Text, Exports.Position, End_Keyword) /= 0;
         if Package_Word (Text, Exports.Position, "protected") /= 0 then
            Protected_Spec_At (Text, Exports, Info);
            if Exports.Position = 0 then return; end if;
         elsif Take_Token (Text, Exports.Position, Function_Keyword) /= 0
           or else Take_Token (Text, Exports.Position, Procedure_Keyword) /= 0
         then
            Package_Signature_At (Text, Exports, Info, False, Next);
            if Next.Position = 0 or else Info.Routine_Count = 0 then Exports := Invalid_State; return; end if;
            Exports.Position := Next.Position;
            Exports.Hiding := Hide_Name (Text, Exports.Hiding,
              Info.Routines (Info.Routine_Count).Spec_Name.First,
              Info.Routines (Info.Routine_Count).Spec_Name.After);
         else
            if Info.Protected_Object /= Packages.No_Name or else Info.Export_Count = Packages.Max_Exports then
               Exports := Invalid_State; return;
            end if;
            if Take_Token (Text, Exports.Position, Subtype_Keyword) /= 0 then
               Next := Subtype_Declaration_At (Text, Exports, False);
               if Next.Position = 0 then Exports := Invalid_State; return; end if;
               declare Item : constant Subtype_Binding := Next.Subtype_Names.Items (Next.Subtype_Names.Count);
               begin
                  if not Package_Name_Fresh (Text, Info, (Item.First, Item.After)) then
                     Exports := Invalid_State; return;
                  end if;
                  Export := (Name => (Item.First, Item.After), Kind => Packages.Integer_Subtype,
                    Bounds => Item.Bounds, Type_Identity => Info.Export_Count + 2, others => <>);
               end;
            else
               Object := Package_Object_At (Text, Exports, Info);
               if Object.Frame.Position = 0 or else not Object.Constant_Object then
                  Exports := Invalid_State; return;
               end if;
               Next := Object.Frame;
               Export := (Name => Object.Name,
                 Kind => Packages.Boolean_Constant, Bounds => Scalars.Full,
                 Type_Name => Object.Mark.Name, Type_Identity => Object.Mark.Identity,
                 Initializer_First => Object.Init_First, Initializer_After => Object.Init_After,
                 Boolean_Value => Object.Boolean_Value);
               if Object.Mark.Kind = Functions.Integer_Kind then
                  Export.Kind := Packages.Integer_Constant;
                  Export.Bounds := Object.Initial_Bounds;
               end if;
            end if;
            Info.Export_Count := Info.Export_Count + 1;
            Info.Exports (Info.Export_Count) := Export;
            Exports := Next;
         end if;
         if Exports.Position <= Before or else not Valid_State (Text, Exports) then
            Exports := Invalid_State; return;
         end if;
      end loop;
      End_First := Skip_At (Text, Take_Token (Text, Exports.Position, End_Keyword));
      End_Last := Name_After (Text, End_First);
      Following := Take_Token (Text, End_Last, Semicolon);
      --  Without Elaborate_Body, a specification containing only these scalar
      --  constants/subtypes does not permit the mandatory package body.
      if Info.Routine_Count = 0
        or else not Packages.Same_Name (Text, (First, Last), (End_First, End_Last))
        or else Following = 0 or else Skip_At (Text, Following) /= Text'Last + 1
      then Exports := Invalid_State;
      else Exports.Position := Following;
      end if;
   end Package_Spec_At;

   type Application_Scan (Count : Scalar_Expressions.Binding_Count) is record
      Scan : Body_Scan (Count);
      Allow_Procedure_Calls : Boolean := True;
      Acquires_Protected : Boolean := False;
   end record;
   function Application_Of (Scan : Body_Scan) return Application_Scan is
     (Count => Scan.Count, Scan => Scan, others => <>);
   function Invalid_Application (Value : Application_Scan) return Application_Scan is
     (Value with delta Scan => Invalid_Body (Value.Scan));

   function Application_Basic
     (Text : String; Context : Body_Context; Input : Application_Scan;
      Catalog : Function_Catalog;
      Procedure_Catalog : Procedures.Metadata) return Application_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input.Scan)
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog),
       Post => Application_Basic'Result.Count = Input.Count
         and then Application_Basic'Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls
         and then Valid_Body (Text, Context, Application_Basic'Result.Scan)
         and then (Application_Basic'Result.Scan.Position = 0
           or else Application_Basic'Result.Scan.Position > Input.Scan.Position)
   is
      Result : Application_Scan (Input.Count) := Input;
      First, After, RHS : Literal_Position;
      Scalar : Scalar_Expressions.Binding_Count;
      Flag : Boolean_Count;
      Definition : Packages.Name_Span;
      Kind : Functions.Scalar_Kind;
      Value : Scalar_Expressions.Expression_Result;
      Head : Procedure_Head;
   begin
      if Catalog.Allows_Protected_Calls and then Catalog.Library_Info.Protected_Object /= Packages.No_Name then
         First := Skip_At (Text, Input.Scan.Position);
         After := Name_After (Text, First);
         RHS := Take_Token (Text, After, Assignment);
         if RHS /= 0 then
            Scalar := Scalar_Target (Text, Context, Input.Scan.Position);
            Flag := Boolean_Target (Text, Context, Input.Scan.Position);
            if Scalar /= 0 or else Flag /= 0 then
               Kind := (if Scalar /= 0 then Functions.Integer_Kind else Functions.Boolean_Kind);
               Value := Read_User_Call (Text, Context, RHS, Input.Scan.Facts, Catalog, Kind, Ordinary_Input,
                 Array_Bindings.Empty_Values, Protected_Getter => True);
               if Value.After /= 0 then
                  if Scalar /= 0 then
                     if not Context.Scalar_Names.Items (Scalar).Mutable or else Scalars.Is_Empty (Value.Bounds)
                       or else not Included (Value.Bounds, Context.Scalar_Names.Items (Scalar).Declared_Bounds)
                     then return Invalid_Application (Input); end if;
                     Definition := (Context.Scalar_Names.Items (Scalar).First, Context.Scalar_Names.Items (Scalar).After);
                     Result.Scan.Facts.Values (Scalar) := Value.Bounds;
                  else
                     if not Context.Boolean_Names.Items (Flag).Mutable then return Invalid_Application (Input); end if;
                     Definition := (Context.Boolean_Names.Items (Flag).First, Context.Boolean_Names.Items (Flag).After);
                  end if;
                  Result.Scan.Position := Take_Token (Text, Value.After, Semicolon);
                  Result.Scan.Reads := Scalar_Expressions.Union_Reads (Input.Scan.Reads, Value.Reads);
                  Result.Scan.Writes := Packages.Union (Input.Scan.Writes,
                    Binding_Read (Catalog, No_Watched_Object, Definition, Kind, False).State_Reads);
                  Result.Scan.Assigned := True;
                  Result.Acquires_Protected := True;
                  if Result.Scan.Position <= Input.Scan.Position or else not Valid_Body (Text, Context, Result.Scan)
                  then return Invalid_Application (Input); end if;
                  return Result;
               end if;
            end if;
         elsif Input.Allow_Procedure_Calls then
            Head := Resolve_Procedure (Text, Context, Catalog, Procedure_Catalog, Input.Scan.Position);
            if Head.Origin = Library_Procedure and then
              (Head.Library_Id <= Catalog.Library_Info.Protected_Routine_Count
               or else Catalog.Library_Info.Routines (Head.Library_Id).Acquires_Protected)
            then
               Result.Scan := Procedure_Call (Text, Context, Input.Scan, Catalog, Procedure_Catalog, Head);
               Result.Scan := Body_Token (Text, Context, Result.Scan, Semicolon);
               Result.Acquires_Protected := True;
               if Result.Scan.Position <= Input.Scan.Position then return Invalid_Application (Input); end if;
               return Result;
            end if;
         end if;
      end if;
      Result.Scan := Basic_Body (Text, Context, Input.Scan, Catalog, Procedure_Catalog, Input.Allow_Procedure_Calls);
      return Result;
   end Application_Basic;

   function Application_Statement
     (Text : String; Context : Body_Context; Input : Application_Scan;
      Catalog : Function_Catalog;
      Procedure_Catalog : Procedures.Metadata) return Application_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input.Scan)
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog),
       Post => Application_Statement'Result.Count = Input.Count
         and then Application_Statement'Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls
         and then Valid_Body (Text, Context, Application_Statement'Result.Scan)
         and then (Application_Statement'Result.Scan.Position = 0
           or else Application_Statement'Result.Scan.Position > Input.Scan.Position),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Input.Scan.Position, Decreases => 1);

   function Application_Tail
     (Text : String; Context : Body_Context; Input : Application_Scan;
      Stop : Body_Stop; Require_One : Boolean;
      Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata)
      return Application_Scan
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input.Scan)
         and then Valid_Function_Catalog (Text, Catalog)
         and then Procedures.Valid_Metadata (Text, Procedure_Catalog),
       Post => Application_Tail'Result.Count = Input.Count
         and then Application_Tail'Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls
         and then Valid_Body (Text, Context, Application_Tail'Result.Scan)
         and then (Application_Tail'Result.Scan.Position = 0
           or else Application_Tail'Result.Scan.Position >= Input.Scan.Position),
       Subprogram_Variant => (Decreases => (Text'Last + 1) - Input.Scan.Position, Decreases => 2)
   is
      Result : Application_Scan (Input.Count) := Input;
      Before : Literal_Position;
      Seen : Boolean := False;
   begin
      while Result.Scan.Position /= 0 and then not At_Body_Stop (Text, Result.Scan.Position, Stop) loop
         pragma Loop_Invariant (Valid_Body (Text, Context, Result.Scan));
         pragma Loop_Invariant (Result.Scan.Position >= Input.Scan.Position);
         pragma Loop_Invariant (Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls);
         pragma Loop_Variant (Increases => Result.Scan.Position);
         Before := Result.Scan.Position;
         Result := Application_Statement (Text, Context, Result, Catalog, Procedure_Catalog);
         if Result.Scan.Position <= Before then return Invalid_Application (Result); end if;
         Seen := True;
      end loop;
      if Result.Scan.Position = 0 or else (Require_One and then not Seen) then
         return Invalid_Application (Result);
      end if;
      return Result;
   end Application_Tail;

   function Application_Statement
     (Text : String; Context : Body_Context; Input : Application_Scan;
      Catalog : Function_Catalog;
      Procedure_Catalog : Procedures.Metadata) return Application_Scan
   is
      Result : Application_Scan (Input.Count) := Input;
      Condition : Condition_Result (Input.Count);
      Yes : Scalar_Flow (Input.Count) := Input.Scan.Facts;
      Have_Yes : Boolean := False;
      First, Last, Start : Literal_Position;
      Low, High : Scalar_Expressions.Expression_Result;
      Bounds : Scalars.Interval;
      Definite : Boolean;
   begin
      if Input.Scan.Position = 0 then return Invalid_Application (Input); end if;
      if Take_Token (Text, Input.Scan.Position, If_Keyword) /= 0 then
         Result.Scan.Position := Take_Token (Text, Result.Scan.Position, If_Keyword);
         loop
            pragma Loop_Invariant (Valid_Body (Text, Context, Result.Scan));
            pragma Loop_Invariant (Valid_Flow (Context, Yes));
            pragma Loop_Invariant (Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls);
            pragma Loop_Invariant (Result.Scan.Position > Input.Scan.Position);
            pragma Loop_Variant (Increases => Result.Scan.Position);
            Start := Result.Scan.Position;
            Read_Condition_Into (Text, Context, Start, Result.Scan.Facts, Condition, Catalog => Catalog);
            if Condition.After = 0 then return Invalid_Application (Input); end if;
            Result.Scan.Reads := Scalar_Expressions.Union_Reads (Result.Scan.Reads, Condition.Reads);
            Result.Scan.Position := Take_Token (Text, Condition.After, Then_Keyword);
            Result.Scan.Facts := Condition.When_True;
            if Result.Scan.Position <= Start then return Invalid_Application (Input); end if;
            Result := Application_Tail
              (Text, Context, Result, Arm_Boundary, True, Catalog, Procedure_Catalog);
            if Result.Scan.Position = 0 then return Invalid_Application (Input); end if;
            if Have_Yes then
               Lemma_Joined_Flow (Context, Yes, Result.Scan.Facts);
               Join_Into (Yes, Result.Scan.Facts);
            else
               Yes := Result.Scan.Facts;
               Have_Yes := True;
            end if;
            Result.Scan.Facts := Condition.When_False;
            exit when Take_Token (Text, Result.Scan.Position, Elsif_Keyword) = 0;
            Result.Scan.Position := Take_Token (Text, Result.Scan.Position, Elsif_Keyword);
            if Result.Scan.Position <= Start then return Invalid_Application (Input); end if;
         end loop;
         if Take_Token (Text, Result.Scan.Position, Else_Keyword) /= 0 then
            Result.Scan.Position := Take_Token (Text, Result.Scan.Position, Else_Keyword);
            Result := Application_Tail
              (Text, Context, Result, End_Only, True, Catalog, Procedure_Catalog);
         end if;
         if Result.Scan.Position = 0 then return Invalid_Application (Input); end if;
         Lemma_Joined_Flow (Context, Result.Scan.Facts, Yes);
         Join_Into (Result.Scan.Facts, Yes);
         Result.Scan := Body_Token (Text, Context, Result.Scan, End_Keyword);
         Result.Scan := Body_Token (Text, Context, Result.Scan, If_Keyword);
         Result.Scan := Body_Token (Text, Context, Result.Scan, Semicolon);
      elsif Take_Token (Text, Input.Scan.Position, For_Keyword) /= 0 then
         if Catalog.Role = Protected_Action then return Invalid_Application (Input); end if;
         Result.Scan.Position := Take_Token (Text, Input.Scan.Position, For_Keyword);
         First := Skip_At (Text, Result.Scan.Position);
         Last := Name_After (Text, First);
         if First = 0 or else Last <= First
           or else (Forbidden_Name (Text, First, Last) and then not Name_Is (Text, First, Last, "string"))
           or else (Context.Dynamic_First /= 0 and then Name_Is (Text, First, Last, "silver_arguments"))
           or else Packages.Same_Name (Text, (First, Last), (Catalog.Library_Info.Name_First, Catalog.Library_Info.Name_After))
           or else Context.Scalar_Names.Count = Scalar_Expressions.Max_Bindings
         then return Invalid_Application (Input); end if;
         if Take_Token (Text, Last, Of_Keyword) /= 0 then
            if Context.Pure then return Invalid_Application (Input); end if;
            Result.Scan.Position := Take_Token (Text, Last, Of_Keyword);
            if Take_Token (Text, Result.Scan.Position, Reverse_Keyword) /= 0 then
               Result.Scan.Position := Take_Token (Text, Result.Scan.Position, Reverse_Keyword);
            end if;
            declare
               Array_First : constant Literal_Position := Skip_At (Text, Result.Scan.Position);
               Array_Last : constant Literal_Position := Name_After (Text, Array_First);
               Target : constant Array_Bindings.Binding_Count := Array_Target (Text, Context, Result.Scan.Position);
            begin
               if Array_First = 0 or else Array_Last <= Array_First
                 or else Equal_Name (Text, First, Last, Array_First, Array_Last)
                 or else Target = 0 or else Context.Array_Names.Items (Target).Mutable
                 or else Context.Array_Names.Items (Target).Boolean_Elements
               then return Invalid_Application (Input); end if;
               Result.Scan.Position := Take_Token (Text, Array_Last, Loop_Keyword);
               Bounds := Context.Array_Names.Items (Target).Component_Bounds;
               Definite := True;
            end;
         else
            Start := Take_Token (Text, Last, In_Keyword);
            if Take_Token (Text, Start, Reverse_Keyword) /= 0 then Start := Take_Token (Text, Start, Reverse_Keyword); end if;
            declare Shape : constant Scalar_Expressions.Expression_Result :=
              Scalar_Expressions.Read_Array_Attribute
                (Text, Start, Context.Scalar_Names, Context.Array_Names, First, Last, Range_Query => True);
            begin
               if Shape.After /= 0 then
                  Result.Scan.Position := Take_Token (Text, Shape.After, Loop_Keyword);
                  Bounds := Shape.Bounds;
                  Definite := True;
               else
                  Low := Read_Counted_Bound (Text, Context, Start, Input.Scan.Facts, First, Last, Catalog => Catalog);
                  High := Read_Counted_Bound (Text, Context,
                    Take_Token (Text, Low.After, Range_Delimiter), Input.Scan.Facts, First, Last, Catalog => Catalog);
                  Result.Scan.Reads := Scalar_Expressions.Union_Reads (Result.Scan.Reads, Scalar_Expressions.Union_Reads (Low.Reads, High.Reads));
                  Result.Scan.Position := Take_Token (Text, High.After, Loop_Keyword);
                  Bounds := (if Scalars.Is_Empty (Low.Bounds) or else Scalars.Is_Empty (High.Bounds)
                    then Scalars.Empty else Scalars.Normalize ((Low.Bounds.Lower, High.Bounds.Upper)));
                  Definite := not Scalars.Is_Empty (Low.Bounds) and then not Scalars.Is_Empty (High.Bounds)
                    and then Low.Bounds.Upper <= High.Bounds.Lower;
               end if;
            end;
         end if;
         if Result.Scan.Position <= Input.Scan.Position then return Invalid_Application (Input); end if;
         Widen_Into (Context, Result.Scan.Facts);
         pragma Assert (Static => Valid_Flow (Context, Result.Scan.Facts));
         declare
            Inner : Body_Context := Context;
            Inside : Application_Scan (Input.Count + 1);
         begin
            Inner.Scalar_Names.Count := Inner.Scalar_Names.Count + 1;
            Inner.Scalar_Names.Items (Inner.Scalar_Names.Count) :=
              (First, Last, Bounds, False, Bounds, False, 0, 0);
            Inside.Scan.Position := Result.Scan.Position;
            Inside.Scan.Target := Result.Scan.Target;
            Inside.Scan.Capacity := Result.Scan.Capacity;
            Inside.Scan.Assigned := Result.Scan.Assigned;
            Inside.Scan.Output := Result.Scan.Output;
            Inside.Allow_Procedure_Calls := Result.Allow_Procedure_Calls;
            Inside.Acquires_Protected := Result.Acquires_Protected;
            Inside.Scan.Reads := Result.Scan.Reads;
            Inside.Scan.Writes := Result.Scan.Writes;
            Inside.Scan.Direct_Uses := Result.Scan.Direct_Uses;
            Inside.Scan.Called_Uses := Result.Scan.Called_Uses;
            Inside.Scan.Output_On_Invalid := Result.Scan.Output_On_Invalid;
            Inside.Scan.Facts.Path := (if Scalars.Is_Empty (Bounds) then Paths.Empty_Context else Result.Scan.Facts.Path);
            Inside.Scan.Facts.Values := (others => Scalars.Empty);
            for I in Result.Scan.Facts.Values'Range loop
               pragma Loop_Invariant
                 (for all Done in Result.Scan.Facts.Values'First .. I - 1 =>
                   Inside.Scan.Facts.Values (Done) = Result.Scan.Facts.Values (Done));
               Inside.Scan.Facts.Values (I) := Result.Scan.Facts.Values (I);
            end loop;
            pragma Assert (Static =>
              (for all I in Result.Scan.Facts.Values'Range =>
                 Inside.Scan.Facts.Values (I) = Result.Scan.Facts.Values (I)));
            pragma Assert (Static =>
              (for all I in 1 .. Context.Scalar_Names.Count =>
                 Inner.Scalar_Names.Items (I) = Context.Scalar_Names.Items (I)));
            pragma Assert (Static => Inner.Declaration_Count = Context.Declaration_Count);
            Inside.Scan.Facts.Values (Inside.Count) := Bounds;
            pragma Assert (Static => not Inner.Scalar_Names.Items (Inside.Count).Mutable);
            pragma Assert (Static => Inside.Count > Inner.Declaration_Count);
            pragma Assert (Static =>
              Included (Inside.Scan.Facts.Values (Inside.Count), Inner.Scalar_Names.Items (Inside.Count).Bounds));
            pragma Assert (Static => Valid_Flow (Inner, Inside.Scan.Facts));
            pragma Assert (Static => Valid_Context (Text, Inner));
            pragma Assert (Static => Inside.Scan.Position <= Text'Last + 1);
            pragma Assert (Static => Inside.Scan.Target <= Inner.Names.Count);
            pragma Assert (Static => Valid_Body (Text, Inner, Inside.Scan));
            Inside := Application_Tail (Text, Inner, Inside, End_Only, True, Catalog, Procedure_Catalog);
            if Inside.Scan.Position = 0 then return Invalid_Application (Input); end if;
            Result.Scan.Position := Inside.Scan.Position;
            Result.Scan.Target := Inside.Scan.Target;
            Result.Scan.Capacity := Inside.Scan.Capacity;
            Result.Scan.Assigned := Inside.Scan.Assigned;
            Result.Scan.Output := Inside.Scan.Output;
            --  Syntactic effects survive even a statically empty loop.
            Result.Scan.Reads := Inside.Scan.Reads;
            Result.Scan.Writes := Inside.Scan.Writes;
            Result.Scan.Direct_Uses := Inside.Scan.Direct_Uses;
            Result.Acquires_Protected := Inside.Acquires_Protected;
            Result.Scan.Called_Uses := Inside.Scan.Called_Uses;
            Result.Scan.Output_On_Invalid := Inside.Scan.Output_On_Invalid;
            if Scalars.Is_Empty (Bounds) then Result.Scan.Facts := Input.Scan.Facts;
            elsif Definite then Result.Scan.Facts.Path := Inside.Scan.Facts.Path;
            else Result.Scan.Facts.Path := Paths.Join (Input.Scan.Facts.Path, Inside.Scan.Facts.Path);
            end if;
         end;
         Result.Scan := Body_Token (Text, Context, Result.Scan, End_Keyword);
         Result.Scan := Body_Token (Text, Context, Result.Scan, Loop_Keyword);
         Result.Scan := Body_Token (Text, Context, Result.Scan, Semicolon);
      else
         return Application_Basic (Text, Context, Input, Catalog, Procedure_Catalog);
      end if;
      if Result.Scan.Position <= Input.Scan.Position or else not Valid_Body (Text, Context, Result.Scan) then
         return Invalid_Application (Input);
      end if;
      return Result;
   end Application_Statement;

   function Routine_Frame
     (Text : String; Globals : Parser_State; Info : Packages.Metadata;
      Routine : Packages.Routine_Index; Position : Literal_Position)
      return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Globals) and then Position <= Text'Last + 1,
       Post => Valid_State (Text, Routine_Frame'Result)
   is
      Result : Parser_State := (Globals with delta Position => Position, Pure => True,
        Direct_Callees => Packages.Empty_Routine_Set,
        Scalar_Names => Scalar_Expressions.Body_Environment (Globals.Scalar_Names));
      Item : constant Packages.Routine := Info.Routines (Routine);
      Parameter : Packages.Formal;
      Mark : Package_Type_Result;
   begin
      if Routine > Info.Routine_Count then return Invalid_State; end if;
      for I in 1 .. Result.Boolean_Names.Count loop
         if Result.Boolean_Names.Items (I).Mutable then Result.Boolean_Names.Items (I).Known := False; end if;
         pragma Loop_Invariant (Valid_State (Text, Result));
      end loop;
      if Item.Count > 0 then
         if Item.Formal_First = 0 or else Item.Formal_First > Info.Parameter_Count
           or else Item.Count > Info.Parameter_Count - Item.Formal_First + 1
         then return Invalid_State; end if;
         --  Even an uninitialized out formal hides a same-spelled global.
         for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop
            Parameter := Info.Parameters (I);
            if not Packages.Valid_Name (Text, Parameter.Body_Name) then return Invalid_State; end if;
            Result := Hide_Outer (Text, Result, Info, Parameter.Body_Name);
            if Result.Position = 0 then return Invalid_State; end if;
            pragma Loop_Invariant (Valid_State (Text, Result));
            pragma Loop_Invariant
              (for all Done in Item.Formal_First .. I =>
                 Packages.Valid_Name (Text, Info.Parameters (Done).Body_Name));
         end loop;
         for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop
            Parameter := Info.Parameters (I);
            if Parameter.Mode /= Procedures.Output then
               Mark := (Name => Parameter.Body_Type_Name, After => Parameter.Body_Type_Name.After,
                 Kind => Parameter.Kind, Bounds => Parameter.Bounds, Identity => Parameter.Type_Identity);
               Append_Package_Formal (Result, Parameter.Body_Name, Mark, Parameter.Mode);
               if Result.Position = 0 then return Invalid_State; end if;
            end if;
         end loop;
      end if;
      if not Valid_State (Text, Result) then return Invalid_State; end if;
      return Result;
   end Routine_Frame;

   procedure Package_Completion_At
     (Text : String; Globals : in out Parser_State; Info : in out Packages.Metadata)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Globals),
       Post => Valid_State (Text, Globals)
         and then (Globals.Position = 0 or else
           (Globals.Position > Globals.Position'Old and then Info.Completed > Info.Completed'Old))
   is
      Original : constant Literal_Position := Globals.Position;
      Header, Frame : Parser_State;
      Item : Packages.Routine;
      Object : Package_Object_Result;
      Reads : Packages.State_Set := Packages.Empty_State_Set;
      Formal : Packages.Formal;
      Mark : Package_Type_Result;
      Index : Packages.Routine_Count_Type;
      First, Last, Value_First, Value_After, Following, Before : Literal_Position;
      Initialized, Prefix_Acquires : Boolean := False;
      Prefix_Callees : Packages.Routine_Set := Packages.Empty_Routine_Set;
   begin
      if Info.Completed >= Info.Routine_Count then Globals := Invalid_State; return; end if;
      Index := Info.Completed + 1;
      Package_Signature_At (Text, Globals, Info, True, Header);
      if Header.Position = 0 then Globals := Invalid_State; return; end if;
      Item := Info.Routines (Index);
      if Item.Count > 0 and then
        (Item.Formal_First = 0 or else Item.Formal_First > Info.Parameter_Count
         or else Item.Count > Info.Parameter_Count - Item.Formal_First + 1)
      then Globals := Invalid_State; return; end if;
      Frame := Routine_Frame (Text, Globals, Info, Index, Header.Position);
      if Frame.Position = 0 then Globals := Invalid_State; return; end if;
      declare
         In_Action : constant Boolean := Index <= Info.Protected_Routine_Count;
         Allows_Effects : constant Boolean := Item.Kind = Packages.Procedure_Routine and then not In_Action;
         Catalog : constant Function_Catalog := Package_Catalog (Frame, Info, Item, In_Action);
      begin
         if Item.Kind = Packages.Function_Routine and then
           Take_Token (Text, Frame.Position, Left_Parenthesis) /= 0
         then
            if In_Action then Globals := Invalid_State; return; end if;
            declare
               Context : constant Body_Context := (Context_Of ((Frame, False, False)) with delta Declaration_Count => 0);
               Value : constant Input_Result := Expression_Body
                 (Text, Context, Frame.Position, (0, Item.Result_Kind, Item.Result_Bounds, 0), Catalog);
            begin
               if Value.After <= Original then Globals := Invalid_State; return; end if;
               Following := Value.After;
               Item.May_Read := Value.Reads.State_Reads;
               Item.Direct_Callees := Value.Reads.Direct_Callees;
               Item.May_Write := Packages.Empty_State_Set;
               Item.Assigned := False;
            end;
         else
            while Take_Token (Text, Frame.Position, Begin_Keyword) = 0 loop
               pragma Loop_Invariant (Valid_State (Text, Frame) and then Frame.Position > 0);
               pragma Loop_Variant (Increases => Frame.Position);
               Before := Frame.Position;
               First := Skip_At (Text, Frame.Position);
               Last := Name_After (Text, First);
               if Item.Count > 0 and then
                 (for some I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 =>
                   Packages.Same_Name (Text, (First, Last), Info.Parameters (I).Body_Name))
               then Globals := Invalid_State; return; end if;
               Object := Package_Object_At (Text, Frame, Info, Local => True, Catalog => Catalog);
               if Object.Frame.Position <= Before then Globals := Invalid_State; return; end if;
               Reads := Packages.Union (Reads, Object.Reads);
               Frame := Object.Frame;
            end loop;
            Frame.Position := Take_Token (Text, Frame.Position, Begin_Keyword);
            if Item.Count > 0 then
               for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop
                  pragma Loop_Invariant (Valid_State (Text, Frame) and then Frame.Position > 0);
                  Formal := Info.Parameters (I);
                  if Formal.Mode = Procedures.Output then
                     if not Packages.Valid_Name (Text, Formal.Body_Name) then Globals := Invalid_State; return; end if;
                     First := Skip_At (Text, Frame.Position);
                     Last := Name_After (Text, First);
                     if not Packages.Same_Name (Text, (First, Last), Formal.Body_Name) then
                        Globals := Invalid_State; return;
                     end if;
                     Value_First := Take_Token (Text, Last, Assignment);
                     declare Context : constant Body_Context :=
                       (Context_Of ((Frame, False, False)) with delta Declaration_Count => 0);
                     begin
                        declare
                           Getter : constant Scalar_Expressions.Expression_Result := Read_User_Call
                             (Text, Context, Value_First, Initial_Flow (Context), Catalog, Formal.Kind,
                              Ordinary_Input, Array_Bindings.Empty_Values, Protected_Getter => True);
                        begin
                           if Getter.After /= 0 then
                              if Formal.Kind = Functions.Integer_Kind and then
                                (Scalars.Is_Empty (Getter.Bounds) or else not Included (Getter.Bounds, Formal.Bounds))
                              then Globals := Invalid_State; return; end if;
                              Value_After := Getter.After;
                              Prefix_Acquires := True;
                              Reads := Packages.Union (Reads, Getter.Reads.State_Reads);
                              Prefix_Callees := Packages.Union_Callees (Prefix_Callees, Getter.Reads.Direct_Callees);
                           else
                              declare Value : constant Input_Result := Read_Function_Input
                                (Text, Context, Value_First, Initial_Flow (Context), Catalog,
                                 (Formal.Body_Name.First, Formal.Body_Name.After, Formal.Kind, Formal.Bounds, 0),
                                 Ordinary_Input, Array_Bindings.Empty_Values);
                              begin
                                 Value_After := Value.After;
                                 Reads := Packages.Union (Reads, Value.Reads.State_Reads);
                                 Prefix_Callees := Packages.Union_Callees (Prefix_Callees, Value.Reads.Direct_Callees);
                              end;
                           end if;
                        end;
                     end;
                     Following := Take_Token (Text, Value_After, Semicolon);
                     if Following <= Frame.Position then Globals := Invalid_State; return; end if;
                     Frame.Position := Following;
                     Initialized := True;
                  end if;
               end loop;
               --  All prefix RHSs use the same frame without any output formal.
               --  Only the completed prefix introduces the writable outputs.
               for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop
                  Formal := Info.Parameters (I);
                  if Formal.Mode = Procedures.Output then
                     if not Packages.Valid_Name (Text, Formal.Body_Name) then Globals := Invalid_State; return; end if;
                     Mark := (Formal.Body_Type_Name, Formal.Body_Type_Name.After,
                       Formal.Kind, Formal.Bounds, Formal.Type_Identity);
                     Append_Package_Formal (Frame, Formal.Body_Name, Mark, Formal.Mode);
                     if Frame.Position = 0 then Globals := Invalid_State; return; end if;
                  end if;
               end loop;
            end if;
            if not Valid_State (Text, Frame) then Globals := Invalid_State; return; end if;
            declare
               Context : constant Body_Context :=
                 (Context_Of ((Frame, Initialized, False), Procedure_Effects => Allows_Effects)
                    with delta Declaration_Count => 0);
               Input : Application_Scan := Application_Of (Body_Of
                 ((Frame, Initialized, False), Procedure_Effects => Allows_Effects));
               Input_Count : constant Scalar_Expressions.Binding_Count := Input.Count;
               Result : Application_Scan (Input_Count);
            begin
               Input.Allow_Procedure_Calls := Allows_Effects;
               Input.Acquires_Protected := Prefix_Acquires;
               Input.Scan.Reads.State_Reads := Reads;
               Input.Scan.Reads.Direct_Callees := Packages.Union_Callees (Frame.Direct_Callees, Prefix_Callees);
               Result := Application_Tail (Text, Context, Input,
                 (if Item.Kind = Packages.Function_Routine then Return_Only else End_Only),
                 Item.Kind = Packages.Procedure_Routine and then not Initialized,
                 Catalog, Procedures.Empty_Metadata);
               if Result.Scan.Position = 0 then Globals := Invalid_State; return; end if;
               if Item.Kind = Packages.Function_Routine then
                  declare Value : constant Input_Result := Function_Return (Text, Context, Result.Scan,
                    (0, Item.Result_Kind, Item.Result_Bounds, 0), Catalog);
                  begin
                     Value_After := Value.After;
                     Result.Scan.Reads := Scalar_Expressions.Union_Reads (Result.Scan.Reads, Value.Reads);
                  end;
                  Result.Scan.Position := Take_Token (Text, Value_After, Semicolon);
                  if Result.Scan.Position = 0 or else Result.Scan.Writes /= Packages.Empty_State_Set then
                     Globals := Invalid_State; return;
                  end if;
               end if;
               First := Skip_At (Text, Take_Token (Text, Result.Scan.Position, End_Keyword));
               Last := Name_After (Text, First);
               Following := Take_Token (Text, Last, Semicolon);
               if Following <= Original or else not Packages.Same_Name (Text, (First, Last), Item.Body_Name) then
                  Globals := Invalid_State; return;
               end if;
               if Item.Kind = Packages.Procedure_Routine then
                  Item.Effects := (if In_Action then Procedures.No_Effects
                                   else Completed_Effects (Result.Scan));
                  Info.Direct_Uses := Names.Union (Info.Direct_Uses, Item.Effects.Direct_Uses);
               end if;
               Item.May_Read := Result.Scan.Reads.State_Reads;
               Item.Direct_Callees := Result.Scan.Reads.Direct_Callees;
               Item.May_Write := Result.Scan.Writes;
               Item.Assigned := Result.Scan.Assigned;
               Item.Acquires_Protected := Result.Acquires_Protected;
            end;
         end if;
         Item.Body_After := Following;
         Info.Routines (Index) := Item;
         Info.Completed := Index;
         Info.Assigned := Info.Assigned or Item.Assigned;
         Globals.Position := Following;
      end;
   end Package_Completion_At;

   procedure Protected_Body_At
     (Text : String; Outer : in out Parser_State; Info : in out Packages.Metadata)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Outer),
       Post => Valid_State (Text, Outer)
         and then (Outer.Position = 0 or else Outer.Position > Outer.Position'Old)
   is
      First : constant Literal_Position := Skip_At
        (Text, Package_Word (Text, Package_Word (Text, Outer.Position, "protected"), "body"));
      Last : constant Literal_Position := Name_After (Text, First);
      Inner : Parser_State := (Outer with delta Position => Take_Token (Text, Last, Is_Keyword));
      Name : Packages.Name_Span;
      Cell : Packages.State_Declaration;
      Before, End_First, End_After : Literal_Position;
   begin
      if Inner.Position = 0 or else not Packages.Same_Name (Text, (First, Last), Info.Protected_Object)
        or else Info.Protected_State_Count = 0 or else Info.Protected_State_Count /= Info.State_Count
        or else Info.Protected_Routine_Count = 0 or else Info.Protected_Routine_Count > Info.Routine_Count
        or else Info.Completed /= 0
      then Outer := Invalid_State; return; end if;
      Info.Protected_Body_Name := (First, Last);
      --  The original spec supplies the identity and declared (not initial) range
      --  of every component. Only the temporary operation frame exposes these cells.
      for I in 1 .. Info.Protected_Routine_Count loop
         pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > 0);
         Name := Info.Routines (I).Spec_Name;
         if not Packages.Valid_Name (Text, Name) then Outer := Invalid_State; return; end if;
         Inner := Hide_Outer (Text, Inner, Info, Name);
         if Inner.Position = 0 then Outer := Invalid_State; return; end if;
      end loop;
      for I in 1 .. Info.Protected_State_Count loop
         pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > 0);
         Cell := Info.States (I);
         if not Packages.Valid_Name (Text, Cell.Name) then Outer := Invalid_State; return; end if;
         Inner := Hide_Outer (Text, Inner, Info, Cell.Name);
         if Inner.Position = 0 then Outer := Invalid_State; return; end if;
         Append_Package_Formal (Inner, Cell.Name,
           (Cell.Type_Name, Cell.Type_Name.After, Cell.Kind, Cell.Declared_Bounds, Cell.Type_Identity),
           Procedures.Input_Output);
         if Inner.Position = 0 or else not Valid_State (Text, Inner) then Outer := Invalid_State; return; end if;
      end loop;
      while Info.Completed < Info.Protected_Routine_Count loop
         pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > 0);
         pragma Loop_Variant (Increases => Info.Completed);
         Before := Inner.Position;
         Package_Completion_At (Text, Inner, Info);
         if Inner.Position <= Before then Outer := Invalid_State; return; end if;
      end loop;
      End_First := Skip_At (Text, Take_Token (Text, Inner.Position, End_Keyword));
      End_After := Name_After (Text, End_First);
      Info.Protected_Body_End := (End_First, End_After);
      Before := Take_Token (Text, End_After, Semicolon);
      if Before <= Outer.Position or else not Packages.Same_Name (Text, Info.Protected_Object, Info.Protected_Body_End)
      then Outer := Invalid_State; else Outer.Position := Before; end if;
   end Protected_Body_At;

   procedure Package_Body_At
     (Text : String; Exports : Parser_State; Info : in out Packages.Metadata;
      Accepted : out Boolean)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Exports)
         and then Info.Units (Units.Package_Body).First <= Text'Last + 1
   is
      Clauses : constant Names.Context_Result := Names.Read_Context (Text, Info.Units (Units.Package_Body).First);
      First : constant Literal_Position := Skip_At (Text,
        Package_Word (Text, Package_Word (Text, Clauses.After, "package"), "body"));
      Last : constant Literal_Position := Name_After (Text, First);
      Globals : Parser_State := (Exports with delta Context_First => Info.Units (Units.Package_Body).First);
      Object : Package_Object_Result;
      End_First, End_Last, Following, Before : Literal_Position;
   begin
      Accepted := False;
      if not Packages.Same_Name (Text, (First, Last), (Info.Name_First, Info.Name_After)) then return; end if;
      Info.IO_Loaded := Clauses.IO_With or Clauses.Arguments_With;
      Info.Body_Name_First := First;
      Info.Body_Name_After := Last;
      Globals.Position := Spark_Pragma_After (Text, Take_Token (Text, Last, Is_Keyword));
      if Globals.Position = 0 then return; end if;
      if Info.Protected_Object /= Packages.No_Name then
         Protected_Body_At (Text, Globals, Info);
         if Globals.Position = 0 then return; end if;
      end if;
      while Take_Token (Text, Globals.Position, Function_Keyword) = 0
        and then Take_Token (Text, Globals.Position, Procedure_Keyword) = 0
        and then Take_Token (Text, Globals.Position, End_Keyword) = 0
      loop
         pragma Loop_Invariant (Valid_State (Text, Globals) and then Globals.Position > 0);
         pragma Loop_Variant (Increases => Globals.Position);
         if Info.State_Count = Packages.Max_States then return; end if;
         Before := Globals.Position;
         Object := Package_Object_At (Text, Globals, Info);
         if Object.Frame.Position <= Before or else Object.Constant_Object then return; end if;
         Info.State_Count := Info.State_Count + 1;
         Info.States (Info.State_Count) := State_Declaration (Object);
         Globals := Object.Frame;
      end loop;
      while Info.Completed < Info.Routine_Count loop
         pragma Loop_Invariant (Valid_State (Text, Globals) and then Globals.Position > 0);
         pragma Loop_Variant (Increases => Info.Completed);
         Before := Globals.Position;
         Package_Completion_At (Text, Globals, Info);
         if Globals.Position <= Before then return; end if;
      end loop;
      End_First := Skip_At (Text, Take_Token (Text, Globals.Position, End_Keyword));
      End_Last := Name_After (Text, End_First);
      Following := Take_Token (Text, End_Last, Semicolon);
      Accepted := Packages.Same_Name (Text, (End_First, End_Last), (Info.Name_First, Info.Name_After))
        and then Following /= 0 and then Skip_At (Text, Following) = Text'Last + 1;
   end Package_Body_At;

   function Imported_Frame
     (Text : String; Exports : Parser_State; Info : Packages.Metadata;
      Position : Literal_Position) return Parser_State
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_State (Text, Exports) and then Position <= Text'Last + 1
         and then Valid_Name_State (Text, Info.Name_First, Info.Name_After)
         and then Info.Units (Units.Main_Body).First <= Text'Last + 1,
       Post => Valid_State (Text, Imported_Frame'Result)
   is
      Result : Parser_State := (Exports with delta Position => Position, Direct_Callees => Packages.Empty_Routine_Set,
        Context_First => Info.Units (Units.Main_Body).First,
        Package_First => Info.Name_First, Package_After => Info.Name_After,
        Pure => False, Hiding => No_Hidden_Marks);
   begin
      for I in 1 .. Result.Scalar_Names.Count loop
         Result.Scalar_Names.Items (I).Qualifier_First := Info.Name_First;
         Result.Scalar_Names.Items (I).Qualifier_After := Info.Name_After;
      end loop;
      for I in 1 .. Result.Boolean_Names.Count loop
         Result.Boolean_Names.Items (I).Qualifier_First := Info.Name_First;
         Result.Boolean_Names.Items (I).Qualifier_After := Info.Name_After;
      end loop;
      for I in 1 .. Result.Subtype_Names.Count loop
         Result.Subtype_Names.Items (I).Qualifier_First := Info.Name_First;
         Result.Subtype_Names.Items (I).Qualifier_After := Info.Name_After;
      end loop;
      Result.Subtype_Names.Hidden_Calls := (others => False);
      Result.Subtype_Names.True_Hidden := False;
      Result.Subtype_Names.False_Hidden := False;
      if not Valid_State (Text, Result) then return Invalid_State; end if;
      return Result;
   end Imported_Frame;

   function Same_Package_Spelling
     (Text : String; Info : Packages.Metadata; Word : String) return Boolean
     with Global => null
   is
   begin
      if not Packages.Valid_Name (Text, (Info.Name_First, Info.Name_After))
        or else Word'Length /= Info.Name_After - Info.Name_First
      then return False; end if;
      for I in Word'Range loop
         if Lowercase (Word (I)) /= Lowercase (Text (Info.Name_First + (I - Word'First))) then return False; end if;
      end loop;
      return True;
   end Same_Package_Spelling;

   function Package_Main_At
     (Sources : Units.Bundle; Exports : Parser_State; Info : Packages.Metadata)
      return Analysis_Result
     with Global => null,
       Pre => Units.Valid (Sources)
         and then Valid_State (Sources.Pool (1 .. Sources.Used), Exports)
         and then Packages.Complete_Metadata (Sources.Pool (1 .. Sources.Used), Info)
   is
      Text : constant String := Sources.Pool (1 .. Sources.Used);
      Imported : constant String := Imported_Package (Units.Unit_Source (Sources, Units.Main_Body));
      pragma Assert (Static => Packages.Valid_Metadata (Text, Info));
      pragma Assert (Static => Packages.Valid_Name (Text, (Info.Name_First, Info.Name_After)));
      pragma Assert (Static => Valid_Name_State (Text, Info.Name_First, Info.Name_After));
      pragma Assert (Static => Info.Units (Units.Main_Body).First <= Text'Last + 1);
      Context_Clauses : constant Names.Context_Result := Names.Read_Context
        (Text, Sources.Units (Units.Main_Body).First, Info.Name_First, Info.Name_After);
      Declaration : Packages.Name_Span;
      Frame : Parser_State;
      Start, Following : Literal_Position;
   begin
      if not Same_Package_Spelling (Text, Info, Imported) or else Context_Clauses.After = 0 then return Invalid_Analysis; end if;
      Declaration.First := Skip_At (Text, Take_Token (Text, Context_Clauses.After, Procedure_Keyword));
      Declaration.After := Take_Token (Text, Declaration.First, Main_Name);
      Start := Spark_Pragma_After (Text, Take_Token (Text, Declaration.After, Is_Keyword));
      if Start = 0 then return Invalid_Analysis; end if;
      Frame := Imported_Frame (Text, Exports, Info, Start);
      if Context_Clauses.Arguments_With then
         declare Bound : constant Parser_State := Argument_At (Text, Frame);
         begin
            if Bound.Position /= 0 then Frame := Bound; end if;
         end;
      end if;
      if Frame.Position = 0 then return Invalid_Analysis; end if;
      Frame := Read_Declarations (Text, Frame, Frame.Dynamic_First /= 0, Info);
      Frame.Position := Take_Token (Text, Frame.Position, Begin_Keyword);
      if Frame.Position = 0 then return Invalid_Analysis; end if;
      declare
         Context : constant Body_Context := Context_Of ((Frame, Frame.Assigned_In_Functions, False));
         Input : constant Application_Scan := Application_Of (Body_Of ((Frame, Frame.Assigned_In_Functions, False)));
         pragma Assert (Static => Valid_State (Text, Frame));
         pragma Assert (Static => Valid_Context (Text, Context));
         pragma Assert (Static => Input.Scan.Position <= Text'Last + 1);
         pragma Assert (Static => Input.Scan.Target <= Context.Names.Count);
         pragma Assert (Static => Valid_Flow (Context, Input.Scan.Facts));
         pragma Assert (Static => Valid_Body (Text, Context, Input.Scan));
         pragma Assert (Static => Functions.Valid_Metadata (Text, Frame.Functions));
         pragma Assert (Static => Procedures.Valid_Metadata (Text, Frame.Procedures));
         Result : constant Application_Scan := Application_Tail
           (Text, Context, Input, End_Only, True, Main_Catalog (Frame, Info), Frame.Procedures);
         Owner_Uses : constant Names.Operation_Set :=
           Names.Union (Frame.Direct_Uses, Completed_Effects (Result.Scan).Direct_Uses);
      begin
         Following := Take_Token (Text, Take_Token
           (Text, Take_Token (Text, Result.Scan.Position, End_Keyword), Main_Name), Semicolon);
         if Following = 0 or else Skip_At (Text, Following) /= Text'Last + 1
           or else Result.Scan.Output_On_Invalid or else not Paths.Completed (Result.Scan.Facts.Path)
           or else (Frame.Dynamic_First = 0 and then Names.Requires_Arguments (Result.Scan.Called_Uses))
         then return Invalid_Analysis; end if;
         return (Accepted => True, Package_Info =>
           (Info with delta Main_Name =>
              (if Info.Protected_Object = Packages.No_Name then Info.Main_Name else Declaration),
            Main_Acquires_Protected => Result.Acquires_Protected,
            Main_Direct_Callees => Packages.Union_Callees (Frame.Direct_Callees, Result.Scan.Reads.Direct_Callees)),
           Main_Functions => Frame.Functions, Main_Procedures => Frame.Procedures,
           Uses_Arguments => Frame.Dynamic_First /= 0,
           Main_Direct_Uses => Procedures.Unit_Uses (Owner_Uses, Frame.Procedures),
           Main_Own_Direct_Uses => Owner_Uses, Main_IO_Loaded => Context_Clauses.IO_With or Context_Clauses.Arguments_With,
           Uses_Assignment => Result.Scan.Assigned, Uses_Output => Result.Scan.Output);
      end;
   end Package_Main_At;

   procedure Charge_Unit
     (Text : String; Remaining : in out Concatenation_Count; Accepted : out Boolean)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
   is
      Position : Cursor := 1;
      First, After_Name, After_Character : Literal_Position;
      Number : Silver_Scalar_Literals.Literal_Result;
      Quoted : Value_Result;
      Charge : Boolean;
   begin
      Accepted := False;
      loop
         pragma Loop_Invariant (Position <= Text'Last + 1);
         pragma Loop_Variant (Increases => Position);
         First := Skip_At (Text, Position);
         if First = 0 then return; end if;
         if First > Text'Last then Accepted := True; return; end if;
         After_Character := Character_Literal_After (Text, First);
         After_Name := Name_After (Text, First);
         Number := Silver_Scalar_Literals.Read_Integer (Text, First);
         Charge := False;
         if After_Character /= 0 then Position := After_Character;
         elsif Text (First) = Character'Val (34) then
            Quoted := Literal_At (Text, First);
            if Quoted.After = 0 then return; end if;
            Position := Quoted.After;
         elsif After_Name /= 0 then
            Charge := Name_Is (Text, First, After_Name, "mod") or else Name_Is (Text, First, After_Name, "rem")
              or else Name_Is (Text, First, After_Name, "abs");
            Position := After_Name;
         elsif Number.After /= 0 then Position := Number.After;
         elsif Text (First) = '/' and then First < Text'Last and then Text (First + 1) = '=' then Position := First + 2;
         else
            Charge := Text (First) in '&' | '+' | '-' | '*' | '/';
            Position := First + 1;
         end if;
         if Charge then
            if Remaining = 0 then return; end if;
            Remaining := Remaining - 1;
         end if;
      end loop;
   end Charge_Unit;

   --  Check both introducers. In particular, a mismatched completion
   --  cannot turn an entry into an ordinary call through the finite path.
   function Entry_Free (Text : String; Info : Packages.Metadata) return Boolean is
     (for all I in 1 .. Info.Routine_Count =>
        not Entry_At (Text, Info.Routines (I).Spec_First)
        and then not Entry_At (Text, Info.Routines (I).Body_First))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;

   function Analyze_Application (Sources : Units.Bundle) return Analysis_Result
     with Global => null,
       Post => (if Analyze_Application'Result.Accepted then
         Units.Valid (Sources)
         and then Analyze_Application'Result.Package_Info.Units = Sources.Units
         and then (if Analyze_Application'Result.Package_Info.Protected_Object /= Packages.No_Name then
           Packages.Has_Main_Declaration (Sources.Pool (1 .. Sources.Used), Analyze_Application'Result.Package_Info))
         and then Packages.Complete_Metadata
           (Sources.Pool (1 .. Sources.Used), Analyze_Application'Result.Package_Info)
         and then Functions.Valid_Metadata
           (Sources.Pool (1 .. Sources.Used), Analyze_Application'Result.Main_Functions)
         and then Procedures.Valid_Metadata
           (Sources.Pool (1 .. Sources.Used), Analyze_Application'Result.Main_Procedures))
   is
      Info : Packages.Metadata := Packages.Empty_Metadata;
      Exports : Parser_State;
      Remaining : Concatenation_Count := Max_Concatenations;
      Accepted : Boolean;
      Result : Analysis_Result;
   begin
      if not Units.Valid (Sources) or else not Allowed_Source (Sources.Pool (1 .. Sources.Used)) then return Invalid_Analysis; end if;
      for Unit in Units.Unit_Kind loop
         Charge_Unit (Normalized (Units.Unit_Source (Sources, Unit)), Remaining, Accepted);
         if not Accepted then return Invalid_Analysis; end if;
      end loop;
      Info.Units := Sources.Units;
      Package_Spec_At (Units.Prefix (Sources, Units.Package_Specification), Info, Exports);
      if Exports.Position = 0 or else not Valid_State (Units.Prefix (Sources, Units.Package_Body), Exports) then return Invalid_Analysis; end if;
      Package_Body_At (Units.Prefix (Sources, Units.Package_Body), Exports, Info, Accepted);
      if not Accepted or else not Packages.Complete_Metadata (Sources.Pool (1 .. Sources.Used), Info)
        or else not Valid_State (Sources.Pool (1 .. Sources.Used), Exports)
      then return Invalid_Analysis; end if;
      Result := Package_Main_At (Sources, Exports, Info);
      if not Result.Accepted or else Result.Package_Info.Units /= Sources.Units
        or else (Result.Package_Info.Protected_Object /= Packages.No_Name
          and then not Packages.Has_Main_Declaration (Sources.Pool (1 .. Sources.Used), Result.Package_Info))
        or else not Packages.Complete_Metadata (Sources.Pool (1 .. Sources.Used), Result.Package_Info)
        or else not Functions.Valid_Metadata (Sources.Pool (1 .. Sources.Used), Result.Main_Functions)
        or else not Procedures.Valid_Metadata (Sources.Pool (1 .. Sources.Used), Result.Main_Procedures)
        or else not Entry_Free (Sources.Pool (1 .. Sources.Used), Result.Package_Info)
      then return Invalid_Analysis; end if;
      return Result;
   end Analyze_Application;

   function Analyze_Model (Sources : Units.Bundle) return Analysis_Result is
     (Analyze_Application (Sources));
   function Analyze (Sources : Units.Bundle) return Analysis_Result is
     (Analyze_Application (Sources));
   function Is_Application_Member (Sources : Units.Bundle) return Boolean is
     (Analyze_Model (Sources).Accepted);
   function Accepts_Application (Sources : Units.Bundle) return Boolean is
     (Analyze (Sources).Accepted);

   function Imported_Package (Main_Source : String) return String is
   begin
      if Main_Source'Length = 0 or else Main_Source'Length > Max_Source_Length
      then return ""; end if;
      declare
         Text : constant String := Normalized (Main_Source);
         Position : Literal_Position := 1;
         Candidate : Silver_Package_Bindings.Name_Span :=
           Silver_Package_Bindings.No_Name;
      begin
         loop
            pragma Loop_Invariant (Position in 1 .. Text'Last + 1);
            pragma Loop_Invariant (Candidate.First = 0
              or else Silver_Package_Bindings.Valid_Name (Text, Candidate));
            pragma Loop_Variant (Increases => Position);
            declare
               First : constant Literal_Position := Skip_At (Text, Position);
               After : constant Literal_Position := Name_After (Text, First);
               With_Clause : constant Boolean :=
                 First > 0 and then After > First
                 and then Name_Is (Text, First, After, "with");
               Use_Clause : constant Boolean :=
                 First > 0 and then After > First
                 and then Name_Is (Text, First, After, "use");
            begin
               exit when not With_Clause and then not Use_Clause;
               Position := After;
               loop
                  pragma Loop_Invariant (Position in After .. Text'Last + 1);
                  pragma Loop_Invariant (Candidate.First = 0
                    or else Silver_Package_Bindings.Valid_Name (Text, Candidate));
                  pragma Loop_Variant (Increases => Position);
                  declare
                     Name_First : constant Literal_Position := Skip_At (Text, Position);
                     Name_After : constant Literal_Position :=
                       Silver_Output_Profile.Name_After (Text, Name_First);
                     Name : constant Silver_Package_Bindings.Name_Span :=
                       (Name_First, Name_After);
                     Comma_After : constant Literal_Position :=
                       Take_Token (Text, Name_After, Comma);
                     Semicolon_After : constant Literal_Position :=
                       Take_Token (Text, Name_After, Semicolon);
                  begin
                     if not Silver_Package_Bindings.Valid_Name (Text, Name)
                       or else (Comma_After = 0 and then Semicolon_After = 0)
                     then return ""; end if;
                     if With_Clause
                       and then not Name_Is (Text, Name_First, Name_After, "silver_io")
                       and then not Name_Is (Text, Name_First, Name_After, "silver_arguments")
                     then
                        if Candidate.First /= 0
                          and then not Silver_Package_Bindings.Same_Name
                            (Text, Candidate, Name)
                        then return ""; end if;
                        Candidate := Name;
                     end if;
                     if Semicolon_After /= 0 then
                        Position := Semicolon_After;
                        exit;
                     end if;
                     Position := Comma_After;
                  end;
               end loop;
            end;
         end loop;
         if Candidate.First = 0 then return ""; end if;
         declare
            Result_Length : constant Natural := Candidate.After - Candidate.First;
            Result : constant String (1 .. Result_Length) :=
              Text (Candidate.First .. Candidate.After - 1);
         begin
            return Result;
         end;
      end;
   end Imported_Package;

   --  Main cannot enter an ordinary wrapper while a worker is running.
   --  The only context item is the package whose task objects are activated.
   function Task_Main
     (Text : String; Start : Literal_Position; Unit_Name : Packages.Name_Span)
      return Packages.Name_Span
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Start <= Text'Last + 1
   is
      First : constant Literal_Position := Skip_At (Text, Take_Token (Text, Start, With_Keyword));
      Last : constant Literal_Position := Name_After (Text, First);
      Name : Packages.Name_Span;
      P : Literal_Position;
   begin
      if not Packages.Same_Name (Text, (First, Last), Unit_Name) then return Packages.No_Name; end if;
      P := Take_Token (Text, Last, Semicolon);
      Name.First := Skip_At (Text, Take_Token (Text, P, Procedure_Keyword));
      Name.After := Take_Token (Text, Name.First, Main_Name);
      P := Spark_Pragma_After (Text, Take_Token (Text, Name.After, Is_Keyword));
      P := Take_Token (Text, Take_Token (Text, Take_Token (Text, P, Begin_Keyword),
        Null_Keyword), Semicolon);
      P := Take_Token (Text, Take_Token (Text, Take_Token (Text, P, End_Keyword),
        Main_Name), Semicolon);
      return (if Skip_At (Text, P) = Text'Last + 1 then Name else Packages.No_Name);
   end Task_Main;

   --  The task grammar has exactly one direct call per worker, no
   --  wrappers and a null Main. Covering two actions with at most two
   --  workers leaves exactly one possible caller of the second action.
   function Valid_Task_Entries (Text : String; Info : Packages.Metadata)
      return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
   is
      Cell : Packages.State_Id;
   begin
      if Entry_Free (Text, Info) then return True; end if;
      if Info.Routine_Count /= 2 or else Info.Protected_Routine_Count /= 2
        or else Entry_At (Text, Info.Routines (1).Spec_First)
        or else Entry_At (Text, Info.Routines (1).Body_First)
        or else not Entry_At (Text, Info.Routines (2).Spec_First)
        or else not Entry_At (Text, Info.Routines (2).Body_First)
      then return False; end if;
      --  Resolve in the original private declarations, before action locals.
      Cell := Packages.Lookup_State (Text, Info,
        Barrier_Name (Text, Info.Routines (2).Body_Name.After));
      return Cell in 1 .. Info.Protected_State_Count
        and then Info.States (Cell).Kind = Functions.Boolean_Kind;
   end Valid_Task_Entries;

   --  All three actuals and the result have exactly the predefined
   --  Integer type. No copy-back or assignment narrows that domain.
   function Scalar_Signatures (Text : String; Info : Packages.Metadata)
      return Boolean is
     (Info.Export_Count = 0 and then Info.State_Count = Info.Protected_State_Count
      and then Info.Protected_Routine_Count = 3 and then Info.Routine_Count = 4
      and then Info.Parameter_Count = 3 and then Info.Routines (1).Count = 0
      and then (for all I in 1 .. 3 =>
        Info.Routines (I).Kind = Packages.Procedure_Routine
        and then Entry_At (Text, Info.Routines (I).Spec_First) = (I = 2)
        and then Info.Routines (I + 1).Formal_First = I
        and then Info.Routines (I + 1).Count = 1
        and then Info.Parameters (I).Mode = (if I = 1 then Procedures.Output else Procedures.Input)
        and then Info.Parameters (I).Kind = Functions.Integer_Kind
        and then Info.Parameters (I).Type_Identity = Packages.Integer_Type
        and then Info.Parameters (I).Bounds = Scalars.Full)
      and then Info.Routines (4).Kind = Packages.Function_Routine
      and then Info.Routines (4).Result_Kind = Functions.Integer_Kind
      and then Info.Routines (4).Result_Type_Identity = Packages.Integer_Type
      and then Info.Routines (4).Result_Bounds = Scalars.Full)
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;

   function Scalar_Actions (Text : String; Info : Packages.Metadata) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
   is
      use type Packages.Routine_Set;
      use type Procedures.Effect_Summary;
      Formal : constant Packages.Formal := Info.Parameters (1);
      Compute : constant Packages.Routine := Info.Routines (4);
      Barrier : Packages.Name_Span;
      Cell : Packages.State_Id;
   begin
      if Info.Completed /= 4 or else Formal.Body_Type_Name.After not in Text'Range
        or else Entry_At (Text, Compute.Body_First)
        or else Compute.Body_Result_Name.After not in Text'Range
        or else Take_Token (Text, Take_Token (Text, Compute.Body_Result_Name.After, Is_Keyword),
                            Left_Parenthesis) /= 0
        or else (for some I in 1 .. 3 =>
          Entry_At (Text, Info.Routines (I).Body_First) /= (I = 2))
        or else Compute.May_Read /= Packages.Empty_State_Set
        or else Compute.May_Write /= Packages.Empty_State_Set
        or else Compute.Direct_Callees /= Packages.Empty_Routine_Set
        or else Compute.Acquires_Protected or else Compute.Effects /= Procedures.No_Effects
      then return False; end if;
      --  Start at the matching formal's original subtype mark, with no
      --  action locals yet in scope. A same-named formal hides the cell.
      Barrier := Barrier_Name (Text, Take_Token (Text, Formal.Body_Type_Name.After, Right_Parenthesis));
      Cell := Packages.Lookup_State (Text, Info, Barrier);
      return Cell in 1 .. Info.Protected_State_Count
        and then Info.States (Cell).Kind = Functions.Boolean_Kind
        and then not Packages.Same_Name (Text, Barrier, Formal.Body_Name);
   end Scalar_Actions;

   --  The common prefix has charged each original unit and read the
   --  protected declaration. Continue in the same package frame. The only
   --  ordinary signature is a function and its formal scope ends at the
   --  semicolon. No ordinary state or additional context is admitted.
   function Inspect_Scalar_Tasks
     (Sources : Units.Bundle; Outer : Parser_State; Protected_Info : Packages.Metadata)
      return Task_Inventory
     with Global => null,
       Pre => Units.Valid (Sources),
       Post => (if Inspect_Scalar_Tasks'Result.Workers.Count > 0 then
         Inspect_Scalar_Tasks'Result.Package_Info.Units = Sources.Units
         and then Packages.Complete_Metadata
           (Sources.Pool (1 .. Sources.Used), Inspect_Scalar_Tasks'Result.Package_Info)
         and then Packages.Has_Main_Declaration
           (Sources.Pool (1 .. Sources.Used), Inspect_Scalar_Tasks'Result.Package_Info)
         and then (for all I in 1 .. Inspect_Scalar_Tasks'Result.Workers.Count =>
           Inspect_Scalar_Tasks'Result.Workers.Items (I).Target in
             1 .. Inspect_Scalar_Tasks'Result.Package_Info.Protected_Routine_Count))
   is
      Info : Packages.Metadata := Protected_Info;
      Frame : Parser_State := Outer;
      Declared, Workers : Silver_Static_Tasks.Topology;
   begin
      declare
         Spec : constant String := Units.Prefix (Sources, Units.Package_Specification);
         Header : Parser_State;
      begin
         if not Valid_State (Spec, Frame) or else Frame.Position = 0
           or else Take_Token (Spec, Frame.Position, Function_Keyword) = 0
         then return No_Tasks; end if;
         Package_Signature_At (Spec, Frame, Info, False, Header);
         if Header.Position = 0 or else not Scalar_Signatures (Spec, Info)
           or else not Packages.Valid_Name (Spec, Info.Routines (4).Spec_Name)
         then return No_Tasks; end if;
         Frame.Position := Header.Position;
         Frame.Hiding := Hide_Name (Spec, Frame.Hiding,
           Info.Routines (4).Spec_Name.First, Info.Routines (4).Spec_Name.After);
         Declared := Silver_Static_Tasks.Scalar_Declarations (Spec, Frame.Position, Info);
         if Declared.Count = 0 then return No_Tasks; end if;
      end;
      declare
         Impl : constant String := Units.Prefix (Sources, Units.Package_Body);
         Start : constant Cursor := Sources.Units (Units.Package_Body).First;
         First : constant Literal_Position := Skip_At (Impl,
           Package_Word (Impl, Package_Word (Impl, Start, "package"), "body"));
         Last : constant Literal_Position := Name_After (Impl, First);
      begin
         if not Valid_State (Impl, Frame)
           or else not Packages.Same_Name (Impl, (First, Last), (Info.Name_First, Info.Name_After))
         then return No_Tasks; end if;
         Info.IO_Loaded := False;
         Info.Body_Name_First := First;
         Info.Body_Name_After := Last;
         Frame.Context_First := Start;
         Frame.Position := Spark_Pragma_After (Impl, Take_Token (Impl, Last, Is_Keyword));
         if Frame.Position = 0 or else not Valid_State (Impl, Frame) then return No_Tasks; end if;
         Protected_Body_At (Impl, Frame, Info);
         if Frame.Position = 0 then return No_Tasks; end if;
         Package_Completion_At (Impl, Frame, Info);
         if Frame.Position = 0 or else not Scalar_Actions (Impl, Info) then return No_Tasks; end if;
         Workers := Silver_Static_Tasks.Scalar_Completions (Impl, Frame.Position, Info, Declared);
         if Workers.Count = 0 then return No_Tasks; end if;
      end;
      declare
         Text : constant String := Sources.Pool (1 .. Sources.Used);
      begin
         if not Packages.Complete_Metadata (Text, Info) then return No_Tasks; end if;
         Info.Main_Name := Task_Main (Text, Sources.Units (Units.Main_Body).First,
           (Info.Name_First, Info.Name_After));
         if Info.Units /= Sources.Units or else not Packages.Has_Main_Declaration (Text, Info)
           or else not Packages.Complete_Metadata (Text, Info)
         then return No_Tasks; end if;
      end;
      return (Workers, Info);
   end Inspect_Scalar_Tasks;

   function Inspect_Tasks (Sources : Units.Bundle) return Task_Inventory is
      Info : Packages.Metadata := Packages.Empty_Metadata;
      Frame : Parser_State;
      Declared, Workers : Silver_Static_Tasks.Topology;
      Remaining : Concatenation_Count := Max_Concatenations;
      Charged : Boolean;
   begin
      if not Units.Valid (Sources) or else not Allowed_Source (Sources.Pool (1 .. Sources.Used)) then
         return No_Tasks;
      end if;
      for Unit in Units.Unit_Kind loop
         Charge_Unit (Normalized (Units.Unit_Source (Sources, Unit)), Remaining, Charged);
         if not Charged then return No_Tasks; end if;
      end loop;
      Info.Units := Sources.Units;
      declare
         Spec : constant String := Units.Prefix (Sources, Units.Package_Specification);
         First : constant Literal_Position := Skip_At (Spec, Package_Word (Spec, 1, "package"));
         Last : constant Literal_Position := Name_After (Spec, First);
      begin
         if not Package_Name_Allowed (Spec, (First, Last)) then return No_Tasks; end if;
         Info.Name_First := First;
         Info.Name_After := Last;
         Frame := (Initial_State with delta
           Position => Spark_Pragma_After (Spec, Take_Token (Spec, Last, Is_Keyword)),
           Package_First => First, Package_After => Last);
         if Frame.Position = 0 or else not Valid_State (Spec, Frame) then return No_Tasks; end if;
         Protected_Spec_At (Spec, Frame, Info);
         if Frame.Position = 0 then return No_Tasks; end if;
         if Info.Protected_Routine_Count = 3 then
            return Inspect_Scalar_Tasks (Sources, Frame, Info);
         end if;
         Declared := Silver_Static_Tasks.Declarations (Spec, Frame.Position, Info);
         if Declared.Count = 0 then return No_Tasks; end if;
      end;
      declare
         Impl : constant String := Units.Prefix (Sources, Units.Package_Body);
         Start : constant Cursor := Sources.Units (Units.Package_Body).First;
         Header : constant Cursor := Silver_Static_Tasks.Task_Context (Impl, Start);
         First : constant Literal_Position := Skip_At (Impl,
           Package_Word (Impl, Package_Word (Impl, Header, "package"), "body"));
         Last : constant Literal_Position := Name_After (Impl, First);
      begin
         if not Valid_State (Impl, Frame)
           or else not Packages.Same_Name (Impl, (First, Last), (Info.Name_First, Info.Name_After))
         then
            return No_Tasks;
         end if;
         Info.IO_Loaded := False;
         Info.Body_Name_First := First;
         Info.Body_Name_After := Last;
         Frame.Context_First := Start;
         Frame.Position := Spark_Pragma_After (Impl, Take_Token (Impl, Last, Is_Keyword));
         if Frame.Position = 0 or else not Valid_State (Impl, Frame) then return No_Tasks; end if;
         Protected_Body_At (Impl, Frame, Info);
         if Frame.Position = 0 then return No_Tasks; end if;
         Workers := Silver_Static_Tasks.Completions (Impl, Frame.Position, Info, Declared, Header /= Start);
         if Workers.Count = 0 then return No_Tasks; end if;
      end;
      --  Every admitted operation has a source caller. No unused, ordinary
      --  or getter routines can smuggle an extra effect into this inventory.
      for I in 1 .. Info.Protected_Routine_Count loop
         if (for all J in 1 .. Workers.Count => Workers.Items (J).Target /= I) then
            return No_Tasks;
         end if;
      end loop;
      declare
         Text : constant String := Sources.Pool (1 .. Sources.Used);
      begin
         if not Packages.Complete_Metadata (Text, Info) then return No_Tasks; end if;
         Info.Main_Name := Task_Main (Text, Sources.Units (Units.Main_Body).First,
           (Info.Name_First, Info.Name_After));
         if Info.Units /= Sources.Units or else not Packages.Has_Main_Declaration (Text, Info)
           or else not Packages.Complete_Metadata (Text, Info)
           or else not Valid_Task_Entries (Text, Info)
         then return No_Tasks; end if;
      end;
      return (Workers, Info);
   end Inspect_Tasks;
end Silver_Output_Profile;
