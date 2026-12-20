with Silver_Profile;
with Silver_Output_Lexical;

package body Silver_Input_Profile with SPARK_Mode => On is
   use Silver_Profile;
   use Silver_Output_Lexical;

   function Bounded (Text : String) return Boolean is
     (Text'First = 1 and then Text'Length in 1 .. Max_Source_Length)
     with Global => null;

   --  All spans are half-open in the one-based source. A zero position
   --  propagates failure, including through nested sequences of tokens.
   type Span is record
      First, After : Literal_Position := 0;
   end record;
   No_Name : constant Span := (0, 0);

   function Next (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text),
       Post => Next'Result = 0 or else Next'Result in Position .. Text'Last + 1
   is
      P : Cursor;
   begin
      if Position not in 1 .. Text'Last + 1 then return 0; end if;
      P := Position;
      Skip_Trivia (Text, P);
      return P;
   end Next;

   function Identifier (Text : String; Position : Literal_Position) return Span
     with Global => null, Pre => Bounded (Text),
       Post => Identifier'Result = No_Name or else
         (Identifier'Result.First in 1 .. Text'Last
          and then Identifier'Result.After in Identifier'Result.First + 1 .. Text'Last + 1)
   is
      First : constant Literal_Position := Next (Text, Position);
      Last : Cursor;
      Matched : Boolean;
   begin
      if First = 0 then return No_Name; end if;
      Last := First;
      Match_Identifier (Text, Last, Matched);
      return (if Matched then (First, Last) else No_Name);
   end Identifier;

   function Valid (Text : String; Name : Span) return Boolean is
     (Name.First > 0 and then Name.First < Name.After and then Name.After <= Text'Last + 1)
     with Global => null, Pre => Bounded (Text);

   function Is_Word (Text : String; Name : Span; Word : String) return Boolean is
     (Valid (Text, Name) and then Name_Is (Text, Name.First, Name.After, Word))
     with Global => null, Pre => Bounded (Text) and then Word'First = 1
       and then Word'Length in 1 .. 16;

   --  Word tokens use whole identifiers. Compound delimiters consume
   --  contiguous bytes, with trivia only before or after the entire token.
   function Take (Text : String; Position : Literal_Position; Token : String)
      return Literal_Position
     with Global => null, Pre => Bounded (Text) and then Token'First = 1
       and then Token'Length in 1 .. 16
   is
      P : constant Literal_Position := Next (Text, Position);
   begin
      if P = 0 then return 0; end if;
      if Is_Letter (Token (1)) then
         declare
            Name : constant Span := Identifier (Text, P);
         begin
            return (if Is_Word (Text, Name, Token) then Name.After else 0);
         end;
      elsif P + Token'Length <= Text'Last + 1
        and then Text (P .. (P + Token'Length) - 1) = Token
      then return P + Token'Length;
      else return 0;
      end if;
   end Take;

   function Number (Text : String; Position : Literal_Position) return Decimal_Result
     with Global => null, Pre => Bounded (Text)
   is
      P : constant Literal_Position := Next (Text, Position);
   begin
      return (if P = 0 then Invalid_Decimal else Read_Capacity (Text, P));
   end Number;

   function Literal (Text : String; Position : Literal_Position) return Decimal_Result
     with Global => null, Pre => Bounded (Text)
   is
      First : constant Literal_Position := Next (Text, Position);
      Last : Cursor;
      Length : Capacity_Value;
      Matched : Boolean;
   begin
      if First = 0 then return Invalid_Decimal; end if;
      Last := First;
      Match_Sized_Literal (Text, Last, Matched, Length);
      return (if Matched then (Last, Length) else Invalid_Decimal);
   end Literal;

   function Flag (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Name : constant Span := Identifier (Text, Position);
   begin
      return (if Is_Word (Text, Name, "true") or else Is_Word (Text, Name, "false")
              then Name.After else 0);
   end Flag;

   function Header (Text : String) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Child : constant Literal_Position :=
        Take (Text, Take (Text, Take (Text, Take (Text, Take (Text, 1, "with"),
          "silver_io"), "."), "input"), ";");
      Main : constant Literal_Position :=
        Take (Text, Take (Text, Take (Text, Child, "procedure"), "main"), "is");
      Mode : constant Literal_Position :=
        Take (Text, Take (Text, Take (Text, Main, "pragma"), "spark_mode"), "(");
   begin
      return Take (Text, Take (Text, Take (Text, Mode, "on"), ")"), ";");
   end Header;

   --  Only declarations and open control constructs occupy stack slots.
   --  Each push consumes source bytes and a loop's name leaves with its
   --  frame. The source bound therefore covers every possible stack depth.
   type Event_Kind is
     (Invalid, Buffer_Object, Integer_Object, Boolean_Object, Main_Body,
      Then_Arm, Else_Arm, Loop_Body, Next_Arm, Last_Arm, Close_Block,
      Read_Call, Output_Call, Basic, Finish);
   type Event is record
      Kind : Event_Kind;
      After : Literal_Position;
      Name : Span;
   end record;
   Failure : constant Event := (Invalid, 0, No_Name);
   subtype Depth is Natural range 0 .. Max_Source_Length;
   type Stack is array (Positive range 1 .. Max_Source_Length) of Event;
   type State is record
      Position : Literal_Position;
      Count : Depth := 0;
      Frames : Stack := (others => Failure);
      Nonempty, Reads, Outputs, Finished : Boolean := False;
   end record;

   Initial : constant State := (Position => 0, others => <>);

   function Top (S : State) return Event_Kind is
     (if S.Count = 0 then Invalid else S.Frames (S.Count).Kind)
     with Global => null;

   function Lookup (Text : String; S : State; Name : Span) return Event
     with Global => null, Pre => Bounded (Text)
   is
   begin
      if not Valid (Text, Name) then return Failure; end if;
      for I in reverse 1 .. S.Count loop
         if Valid (Text, S.Frames (I).Name) and then Equal_Name
           (Text, Name.First, Name.After, S.Frames (I).Name.First, S.Frames (I).Name.After)
         then return S.Frames (I); end if;
      end loop;
      return Failure;
   end Lookup;

   function Fresh (Text : String; S : State; Name : Span) return Boolean is
     (Valid (Text, Name) and then not Forbidden_Name (Text, Name.First, Name.After)
      and then not Is_Word (Text, Name, "integer")
      and then not Is_Word (Text, Name, "boolean")
      and then not Is_Word (Text, Name, "true")
      and then not Is_Word (Text, Name, "false")
      and then Lookup (Text, S, Name).Kind = Invalid)
     with Global => null, Pre => Bounded (Text);

   function Declaration (Text : String; S : State; Name : Span) return Event
     with Global => null, Pre => Bounded (Text)
   is
      Mark : constant Span := Identifier (Text, Take (Text, Name.After, ":"));
      Start : constant Literal_Position := Take (Text, Mark.After, ":=");
   begin
      if not Fresh (Text, S, Name) then return Failure; end if;
      if Is_Word (Text, Mark, "string") then
         declare
            Item : constant Decimal_Result := Literal (Text, Start);
         begin
            if Item.Value /= Buffer_Length then return Failure; end if;
            return (Buffer_Object, Take (Text, Item.After, ";"), Name);
         end;
      elsif Is_Word (Text, Mark, "integer") then
         return (Integer_Object, Take (Text, Number (Text, Start).After, ";"), Name);
      elsif Is_Word (Text, Mark, "boolean") then
         return (Boolean_Object, Take (Text, Flag (Text, Start), ";"), Name);
      else return Failure;
      end if;
   end Declaration;

   function Comparison (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Equal : constant Literal_Position := Take (Text, Position, "=");
   begin
      return (if Equal /= 0 then Equal else Take (Text, Position, "/="));
   end Comparison;

   function Prefix_Test (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Low : constant Decimal_Result := Number (Text, Take (Text, Position, "("));
      High : constant Decimal_Result := Number (Text, Take (Text, Low.After, ".."));
      Item : constant Decimal_Result :=
        Literal (Text, Comparison (Text, Take (Text, High.After, ")")));
   begin
      return (if Low.Value = 1 and then High.Value in 1 .. Buffer_Length
              and then Item.Value = High.Value then Item.After else 0);
   end Prefix_Test;

   function Atom (Text : String; S : State; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Negation : constant Literal_Position := Take (Text, Position, "not");
      Name : constant Span :=
        Identifier (Text, (if Negation = 0 then Position else Negation));
      Binding : constant Event := Lookup (Text, S, Name);
   begin
      if Binding.Kind = Boolean_Object then return Name.After;
      elsif Negation /= 0 then return 0;
      elsif Binding.Kind in Integer_Object | Loop_Body then
         return Number (Text, Comparison (Text, Name.After)).After;
      elsif Binding.Kind = Buffer_Object then return Prefix_Test (Text, Name.After);
      else return 0;
      end if;
   end Atom;

   --  A condition has at least one atom. Once the first connector selects
   --  a chain, the only other possible continuation is the final "then".
   function Guard (Text : String; S : State; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      P : Literal_Position := Atom (Text, S, Position);
      Conjunction : constant Boolean := Take (Text, P, "and") /= 0;
      Link, Tail : Literal_Position;
   begin
      while P /= 0 loop
         pragma Loop_Variant (Increases => P);
         Link := (if Conjunction then Take (Text, P, "and") else Take (Text, P, "or"));
         exit when Link = 0;
         Tail := Atom (Text, S, (if Conjunction then Take (Text, Link, "then")
                                else Take (Text, Link, "else")));
         if Tail <= P then return 0; end if;
         P := Tail;
      end loop;
      return Take (Text, P, "then");
   end Guard;

   function Counted_Loop (Text : String; S : State; Position : Literal_Position) return Event
     with Global => null, Pre => Bounded (Text)
   is
      Name : constant Span := Identifier (Text, Position);
      Low : constant Decimal_Result := Number (Text, Take (Text, Name.After, "in"));
      High : constant Decimal_Result := Number (Text, Take (Text, Low.After, ".."));
   begin
      return (if Fresh (Text, S, Name) then
                (Loop_Body, Take (Text, High.After, "loop"), Name)
              else Failure);
   end Counted_Loop;

   function IO_Call (Text : String; S : State; Position : Literal_Position) return Event
     with Global => null, Pre => Bounded (Text)
   is
      Prefix : constant Literal_Position := Take (Text, Position, ".");
      Put : constant Literal_Position := Take (Text, Prefix, "put_line");
   begin
      if Put /= 0 then
         declare
            Item : constant Decimal_Result := Literal (Text, Take (Text, Put, "("));
         begin
            return (Output_Call, Take (Text, Take (Text, Item.After, ")"), ";"), No_Name);
         end;
      end if;
      declare
         Child : constant Literal_Position := Take (Text, Take (Text, Prefix, "input"), ".");
         Read : constant Literal_Position := Take (Text, Child, "read_line");
         Line : constant Span := Identifier (Text, Take (Text, Read, "("));
         Count : constant Span := Identifier (Text, Take (Text, Line.After, ","));
         Status : constant Span := Identifier (Text, Take (Text, Count.After, ","));
         A : constant Event := Lookup (Text, S, Line);
         B : constant Event := Lookup (Text, S, Count);
         C : constant Event := Lookup (Text, S, Status);
      begin
         --  Only whole mutable objects qualify. The buffer has a distinct
         --  type, and the two scalar slots need distinct defining names.
         if A.Kind /= Buffer_Object or else B.Kind /= Integer_Object
           or else C.Kind /= Integer_Object or else B.Name.First = C.Name.First
         then return Failure; end if;
         return (Read_Call, Take (Text, Take (Text, Status.After, ")"), ";"), No_Name);
      end;
   end IO_Call;

   function Close (Text : String; S : State; Position : Literal_Position) return Event
     with Global => null, Pre => Bounded (Text)
   is
   begin
      if not S.Nonempty then return Failure; end if;
      case Top (S) is
         when Main_Body =>
            declare
               Last : constant Literal_Position :=
                 Next (Text, Take (Text, Take (Text, Position, "main"), ";"));
            begin
               return (if Last = Text'Last + 1 and then S.Reads
                       then (Finish, Last, No_Name) else Failure);
            end;
         when Then_Arm | Else_Arm =>
            return (Close_Block, Take (Text, Take (Text, Position, "if"), ";"), No_Name);
         when Loop_Body =>
            return (Close_Block, Take (Text, Take (Text, Position, "loop"), ";"), No_Name);
         when others => return Failure;
      end case;
   end Close;

   function Read_Event (Text : String; S : State) return Event
     with Global => null, Pre => Bounded (Text)
   is
      Name : constant Span := Identifier (Text, S.Position);
   begin
      if Name = No_Name then return Failure; end if;
      if Top (S) in Invalid .. Boolean_Object then
         if Is_Word (Text, Name, "begin") then return (Main_Body, Name.After, No_Name); end if;
         return Declaration (Text, S, Name);
      elsif Is_Word (Text, Name, "end") then return Close (Text, S, Name.After);
      elsif Is_Word (Text, Name, "for") then return Counted_Loop (Text, S, Name.After);
      elsif Is_Word (Text, Name, "if") then
         return (Then_Arm, Guard (Text, S, Name.After), No_Name);
      elsif Is_Word (Text, Name, "elsif") then
         if not S.Nonempty or else Top (S) /= Then_Arm then return Failure; end if;
         return (Next_Arm, Guard (Text, S, Name.After), No_Name);
      elsif Is_Word (Text, Name, "else") then
         if not S.Nonempty or else Top (S) /= Then_Arm then return Failure; end if;
         return (Last_Arm, Name.After, No_Name);
      elsif Is_Word (Text, Name, "null") then
         return (Basic, Take (Text, Name.After, ";"), No_Name);
      elsif Is_Word (Text, Name, "silver_io") then
         return IO_Call (Text, S, Name.After);
      elsif Lookup (Text, S, Name).Kind = Boolean_Object then
         return (Basic, Take (Text, Flag (Text, Take (Text, Name.After, ":=")), ";"), No_Name);
      else return Failure;
      end if;
   end Read_Event;

   function Step (Text : String; S : State) return State
     with Global => null, Pre => Bounded (Text),
       Post => Step'Result.Position = 0
         or else Step'Result.Position in S.Position + 1 .. Text'Last + 1
   is
      Item : constant Event := Read_Event (Text, S);
      Bad : constant State := (S with delta Position => 0);
   begin
      if Item.After not in S.Position + 1 .. Text'Last + 1 then return Bad; end if;
      case Item.Kind is
         when Invalid => return Bad;
         when Buffer_Object .. Loop_Body =>
            if S.Count = Max_Source_Length then return Bad; end if;
            return (S with delta Position => Item.After, Count => S.Count + 1,
                    Frames => (S.Frames with delta S.Count + 1 => Item), Nonempty => False);
         when Next_Arm =>
            return (S with delta Position => Item.After, Nonempty => False);
         when Last_Arm =>
            if S.Count = 0 then return Bad; end if;
            return (S with delta Position => Item.After, Nonempty => False,
                    Frames => (S.Frames with delta S.Count => (Else_Arm, Item.After, No_Name)));
         when Close_Block =>
            if S.Count = 0 then return Bad; end if;
            return (S with delta Position => Item.After, Count => S.Count - 1, Nonempty => True);
         when Read_Call | Output_Call | Basic =>
            return (S with delta Position => Item.After, Nonempty => True,
                    Reads => S.Reads or Item.Kind = Read_Call,
                    Outputs => S.Outputs or Item.Kind = Output_Call);
         when Finish =>
            return (S with delta Position => Item.After, Finished => True);
      end case;
   end Step;

   function Suffix (Text : String; S : State) return Analysis_Result
     with Global => null, Ghost => Static, Pre => Bounded (Text),
       Subprogram_Variant => (Increases => S.Position);
   function Suffix (Text : String; S : State) return Analysis_Result is
     (if S.Position = 0 then Invalid_Analysis
      elsif S.Finished then (True, S.Outputs)
      else (declare After : constant State := Step (Text, S);
            begin (if After.Position = 0 then Invalid_Analysis else Suffix (Text, After))));

   function Normalized (Source : String) return String
     with Global => null, Pre => Source'Length <= Max_Source_Length,
       Post => Normalized'Result'First = 1 and then Normalized'Result'Length = Source'Length
         and then Normalized'Result = Source
   is
      Text : constant String (1 .. Source'Length) := Source;
   begin
      return Text;
   end Normalized;

   function Admissible_Bytes (Source : String) return Boolean is
     (Source'Length in 1 .. Max_Source_Length
      and then (for all C of Source => Is_Allowed_Character (C)))
     with Global => null;

   function Analyze_Model (Source : String) return Analysis_Result is
     (if not Admissible_Bytes (Source) then Invalid_Analysis
      else (declare Text : constant String := Normalized (Source);
            begin Suffix (Text, (Initial with delta Position => Header (Text)))));

   function Analyze (Source : String) return Analysis_Result is
   begin
      if not Admissible_Bytes (Source) then return Invalid_Analysis; end if;
      declare
         Text : constant String := Normalized (Source);
         S : State := (Initial with delta Position => Header (Text));
      begin
         while S.Position /= 0 and then not S.Finished loop
            pragma Loop_Invariant (Static => Suffix (Text, S) = Analyze_Model (Source));
            pragma Loop_Variant (Increases => S.Position);
            S := Step (Text, S);
         end loop;
         return (if S.Position = 0 then Invalid_Analysis else (True, S.Outputs));
      end;
   end Analyze;
end Silver_Input_Profile;
