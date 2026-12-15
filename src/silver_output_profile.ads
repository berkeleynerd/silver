with Silver_Profile;
with Silver_Function_Bindings;
with Silver_Procedure_Bindings;
with Silver_Names;
with Silver_Application_Units;
with Silver_Package_Bindings;
with Silver_Static_Tasks;

package Silver_Output_Profile
  with SPARK_Mode => On
is
   use type Silver_Function_Bindings.Metadata;
   use type Silver_Procedure_Bindings.Metadata;
   use type Silver_Names.Operation_Set;
   use type Silver_Application_Units.Span_Array;
   Max_Source_Length : constant Positive := 4_096;
   Max_Expression_Operands : constant Positive := 64;
   --  Retain a source-wide operator budget; actual proof cost also depends on
   --  expression position, statement density and control-flow context.
   Max_Concatenations : constant Positive := 63;
   --  A single-name declaration needs at least twelve bytes (A:String:=B;).
   --  This storage bound cannot constrain a source within the source limit.
   Max_Bindings : constant Positive := Max_Source_Length / 12;
   Comment_Introducer : constant String (1 .. 2) := "--";

   type Token_Kind is
     (With_Keyword, IO_Name, Procedure_Keyword, Main_Name, Is_Keyword,
      Pragma_Keyword, SPARK_Mode_Name, On_Name, Begin_Keyword, Put_Line_Name,
      End_Keyword, Left_Parenthesis, Right_Parenthesis, Semicolon, Dot,
      String_Literal, Colon, Constant_Keyword, String_Name, Assignment,
      Arguments_Name, First_Or_Default_Name, If_Keyword, Input_Is_Valid_Name,
      Then_Keyword, Else_Keyword, Elsif_Keyword, Reject_Name, Ampersand, And_Keyword,
      Or_Keyword, Not_Keyword, Not_Equal, Less, Greater, Greater_Equal,
      Apostrophe, Length_Name, Less_Equal, Capacity_Literal, Equal,
      Argument_Declaration, Declarations, Assignment_Target, Target_Reference,
      Dynamic_Reference, Assignment_Value, Output_Expression, Comparison_Expression,
      Null_Keyword, Statements, Context_Clauses, Integer_Name,
      For_Keyword, In_Keyword, Reverse_Keyword, Loop_Keyword, Range_Delimiter,
      Range_Keyword, Array_Keyword, Of_Keyword, Comma, Arrow, Subtype_Keyword,
      Boolean_Name, True_Name, False_Name, Xor_Keyword, Character_Name, Function_Keyword, Return_Keyword, Out_Keyword, Type_Keyword);

   function Is_Word_Token (Token : Token_Kind) return Boolean
     with Global => null,
       Post => Is_Word_Token'Result = (Token_Kind'Pos (Token) in 0 .. 10
         or else Token in Constant_Keyword | String_Name | Arguments_Name
           | First_Or_Default_Name | If_Keyword | Input_Is_Valid_Name
           | Then_Keyword | Else_Keyword | Elsif_Keyword | Reject_Name | And_Keyword | Length_Name
           | Or_Keyword | Not_Keyword | Null_Keyword | Integer_Name
           | For_Keyword | In_Keyword | Reverse_Keyword | Loop_Keyword | Range_Keyword | Array_Keyword | Of_Keyword | Subtype_Keyword
           | Boolean_Name | True_Name | False_Name | Xor_Keyword | Character_Name | Function_Keyword | Return_Keyword | Out_Keyword | Type_Keyword);

   type Token_Sequence is array (Positive range <>) of Token_Kind;
   --  Shared declaration and statement rules live within two outer shells.
   type Form_Kind is
     (Direct_Form, Argument_Form);
   function Tokens (Form : Form_Kind) return Token_Sequence
     with Global => null,
       Post => Tokens'Result'First = 1
         and then Tokens'Result'Length in 1 .. 100;
   function Is_Argument_Form (Form : Form_Kind) return Boolean is
     (Form = Argument_Form);
   function Spelling (Token : Token_Kind) return String
     with Global => null,
       Post => Spelling'Result'First = 1
         and then Spelling'Result'Length in 1 .. 16;

   function Function_Model (Source : String) return Silver_Function_Bindings.Metadata
     with Ghost => Static, Global => null;
   function Local_Functions (Source : String) return Silver_Function_Bindings.Metadata
     with Global => null,
       Post => (Static => Local_Functions'Result = Function_Model (Source));

   function Procedure_Model (Source : String) return Silver_Procedure_Bindings.Metadata
     with Ghost => Static, Global => null;
   function Local_Procedures (Source : String) return Silver_Procedure_Bindings.Metadata
     with Global => null,
       Post => (Static => Local_Procedures'Result = Procedure_Model (Source));

   --  The physical Main unit includes even uncalled local procedures. An
   --  owner-specific report check can select Main's own declarations and statements.
   function Direct_Uses_Model (Source : String; Include_Local_Procedures : Boolean := True) return Silver_Names.Operation_Set
     with Ghost => Static, Global => null;
   function Direct_Uses (Source : String; Include_Local_Procedures : Boolean := True) return Silver_Names.Operation_Set
     with Global => null,
       Post => (Static => Direct_Uses'Result = Direct_Uses_Model (Source, Include_Local_Procedures));

   function Is_Member (Source : String) return Boolean
     with Ghost => Static, Global => null;
   function Has_Arguments (Source : String) return Boolean
     with Ghost => Static, Global => null;
   function Uses_Arguments (Source : String) return Boolean
     with Global => null,
       Post => (Static => Uses_Arguments'Result = Has_Arguments (Source));
   function Has_Assignment (Source : String) return Boolean
     with Ghost => Static, Global => null;
   function Uses_Assignment (Source : String) return Boolean
     with Global => null,
       Post => (Static => Uses_Assignment'Result = Has_Assignment (Source));
   function Has_Output (Source : String) return Boolean
     with Ghost => Static, Global => null;
   function Uses_Output (Source : String) return Boolean
     with Global => null,
       Post => (Static => Uses_Output'Result = Has_Output (Source));
   function Accepts (Source : String) return Boolean
     with Global => null,
       Post => (Static => Accepts'Result = Is_Member (Source));

   --  Discovery chooses only the single simple application package named by
   --  Main's context clauses. It is not a membership or filesystem operation.
   --  The empty result also covers absent, ambiguous and malformed discovery.
   function Imported_Package (Main_Source : String) return String
     with Global => null,
       Post => Imported_Package'Result'First = 1
         and then (Imported_Package'Result'Length = 0
           or else Silver_Package_Bindings.Is_Identifier (Imported_Package'Result));

   type Analysis_Result is record
      Accepted : Boolean := False;
      Package_Info : Silver_Package_Bindings.Metadata :=
        Silver_Package_Bindings.Empty_Metadata;
      Main_Functions : Silver_Function_Bindings.Metadata :=
        Silver_Function_Bindings.Empty_Metadata;
      Main_Procedures : Silver_Procedure_Bindings.Metadata :=
        Silver_Procedure_Bindings.Empty_Metadata;
      Main_Direct_Uses, Main_Own_Direct_Uses : Silver_Names.Operation_Set := Silver_Names.No_Operations;
      Main_IO_Loaded : Boolean := False;
      Uses_Arguments, Uses_Assignment, Uses_Output : Boolean := False;
   end record;
   Invalid_Analysis : constant Analysis_Result := (others => <>);

   --  All names, including Main-local callables, use offsets into Sources.Pool.
   --  Each reader is nevertheless bounded by the original unit's own EOF.
   function Analyze_Model (Sources : Silver_Application_Units.Bundle)
      return Analysis_Result
     with Ghost => Static, Global => null;
   function Analyze (Sources : Silver_Application_Units.Bundle)
      return Analysis_Result
     with Global => null,
       Post => (Runtime =>
         (if Analyze'Result.Accepted then
           Silver_Application_Units.Valid (Sources)
           and then Analyze'Result.Package_Info.Units = Sources.Units
           and then (if Analyze'Result.Package_Info.Protected_Object.First /= 0 then
             Silver_Package_Bindings.Has_Main_Declaration
               (Sources.Pool (1 .. Sources.Used), Analyze'Result.Package_Info))
           and then Silver_Package_Bindings.Complete_Metadata
             (Sources.Pool (1 .. Sources.Used), Analyze'Result.Package_Info)
           and then Silver_Function_Bindings.Valid_Metadata
             (Sources.Pool (1 .. Sources.Used), Analyze'Result.Main_Functions)
           and then Silver_Procedure_Bindings.Valid_Metadata
             (Sources.Pool (1 .. Sources.Used), Analyze'Result.Main_Procedures)),
         Static => Analyze'Result = Analyze_Model (Sources));
   function Is_Application_Member (Sources : Silver_Application_Units.Bundle) return Boolean
     with Ghost => Static, Global => null;
   function Accepts_Application (Sources : Silver_Application_Units.Bundle) return Boolean
     with Global => null,
       Post => (Static => Accepts_Application'Result = Is_Application_Member (Sources));

   --  A nonzero count identifies a complete static task source inventory.
   --  Keep this result separate from the terminating application analysis.
   type Task_Inventory is record
      Workers : Silver_Static_Tasks.Topology := Silver_Static_Tasks.Empty;
      Package_Info : Silver_Package_Bindings.Metadata :=
        Silver_Package_Bindings.Empty_Metadata;
   end record;
   No_Tasks : constant Task_Inventory := (others => <>);

   function Inspect_Tasks (Sources : Silver_Application_Units.Bundle)
      return Task_Inventory
     with Global => null,
       Post => (if Inspect_Tasks'Result.Workers.Count > 0 then
         Silver_Application_Units.Valid (Sources)
         and then Inspect_Tasks'Result.Package_Info.Units = Sources.Units
         and then Silver_Package_Bindings.Complete_Metadata
           (Sources.Pool (1 .. Sources.Used), Inspect_Tasks'Result.Package_Info)
         and then Silver_Package_Bindings.Has_Main_Declaration
           (Sources.Pool (1 .. Sources.Used), Inspect_Tasks'Result.Package_Info)
         and then (for all I in 1 .. Inspect_Tasks'Result.Workers.Count =>
           Inspect_Tasks'Result.Workers.Items (I).Target in
             1 .. Inspect_Tasks'Result.Package_Info.Protected_Routine_Count));
end Silver_Output_Profile;
