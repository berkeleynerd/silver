with Silver_Scalar_Literals;

package body Silver_Static_Tasks with SPARK_Mode => On is
   use type Packages.Name_Span;
   use type Packages.Routine_Kind;
   subtype Span is Packages.Name_Span;

   --  Zero propagates through every lexical step. In particular a missing
   --  token cannot restart the scan at the start of a later compilation unit.
   function Next (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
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
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
       Post => Identifier'Result = Packages.No_Name or else
         (Identifier'Result.First in 1 .. Text'Last
          and then Identifier'Result.After in Identifier'Result.First + 1 .. Text'Last + 1)
   is
      First : constant Literal_Position := Next (Text, Position);
      Last : Cursor;
      Found : Boolean;
   begin
      if First = 0 then return Packages.No_Name; end if;
      Last := First;
      Match_Identifier (Text, Last, Found);
      return (if Found then (First, Last) else Packages.No_Name);
   end Identifier;

   function Word (Text : String; Position : Literal_Position; Expected : String)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length
         and then Expected'First = 1 and then Expected'Length in 1 .. 16
   is
      Name : constant Span := Identifier (Text, Position);
   begin
      return (if Name.First /= 0 and then Name_Is (Text, Name.First, Name.After, Expected)
              then Name.After else 0);
   end Word;

   function Mark (Text : String; Position : Literal_Position; Expected : Character)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length
   is
      P : constant Literal_Position := Next (Text, Position);
   begin
      return (if P in Text'Range and then Text (P) = Expected then P + 1 else 0);
   end Mark;

   function Footer (Text : String; Position : Literal_Position; Unit_Name : Span)
      return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length
   is
      Name : constant Span := Identifier (Text, Word (Text, Position, "end"));
   begin
      return Packages.Same_Name (Text, Name, Unit_Name)
        and then Next (Text, Mark (Text, Name.After, ';')) = Text'Last + 1;
   end Footer;

   function Allowed (Text : String; Name, Unit_Name, Object_Name : Span) return Boolean is
     (Packages.Valid_Name (Text, Name)
      and then not Forbidden_Name (Text, Name.First, Name.After)
      and then not Packages.Same_Name (Text, Name, Unit_Name)
      and then not Packages.Same_Name (Text, Name, Object_Name)
      --  Visible tasks must not hide the predefined marks or Boolean
      --  literals when the protected body is read.
      and then not Name_Is (Text, Name.First, Name.After, "boolean")
      and then not Name_Is (Text, Name.First, Name.After, "integer")
      and then not Name_Is (Text, Name.First, Name.After, "true")
      and then not Name_Is (Text, Name.First, Name.After, "false"))
     with Global => null;

   function Declarations
     (Text : String; Start : Literal_Position; Info : Packages.Metadata)
      return Topology
   is
      Unit_Name : constant Span := (Info.Name_First, Info.Name_After);
      Result : Topology;
      P : Literal_Position := Start;
      Name : Span;
   begin
      if Info.Export_Count /= 0 or else Info.Protected_Routine_Count = 0
        or else Info.Protected_Routine_Count /= Info.Routine_Count
        or else not Packages.Valid_Name (Text, Info.Protected_Object)
      then return Empty; end if;
      for I in Worker_Index loop
         Name := Identifier (Text, Word (Text, P, "task"));
         if not Allowed (Text, Name, Unit_Name, Info.Protected_Object)
           or else (I = 2 and then Packages.Same_Name (Text, Name, Result.Items (1).Declaration))
         then return Empty; end if;
         Result.Items (I).Declaration := Name;
         Result.Count := I;
         P := Mark (Text, Name.After, ';');
         if Footer (Text, P, Unit_Name) then return Result; end if;
      end loop;
      return Empty;
   end Declarations;

   function Resolve (Text : String; Name : Span; Info : Packages.Metadata)
      return Packages.Routine_Count_Type
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
       Post => Resolve'Result <= Info.Protected_Routine_Count
   is
   begin
      for I in 1 .. Info.Protected_Routine_Count loop
         if Packages.Same_Name (Text, Name, Info.Routines (I).Spec_Name) then
            return (if Info.Routines (I).Kind = Packages.Procedure_Routine
                     and then Info.Routines (I).Count = 0 then I else 0);
         end if;
      end loop;
      return 0;
   end Resolve;

   function Real_Time (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length
   is
   begin
      return Word (Text, Mark (Text, Word (Text, Position, "ada"), '.'), "real_time");
   end Real_Time;

   function Task_Context (Text : String; Start : Cursor) return Cursor is
      After : constant Literal_Position := Mark (Text, Real_Time (Text, Word (Text, Start, "with")), ';');
   begin
      return (if After in Start + 1 .. Text'Last + 1 then After else Start);
   end Task_Context;

   --  Both compound delimiters must be contiguous, even though trivia can
   --  separate any two complete tokens.
   function Pair (Text : String; Position : Literal_Position; Lead : Character)
      return Literal_Position
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length
   is
      P : constant Literal_Position := Next (Text, Position);
   begin
      return (if P in 1 .. Text'Last - 1 and then Text (P) = Lead and then Text (P + 1) = '='
              then P + 2 else 0);
   end Pair;

   function Unhidden (Text : String; Name : Span) return Boolean is
     (Packages.Valid_Name (Text, Name)
      and then not Name_Is (Text, Name.First, Name.After, "ada")
      and then not Name_Is (Text, Name.First, Name.After, "period")
      and then not Name_Is (Text, Name.First, Name.After, "next"))
     with Global => null;

   --  Both unit constructors take an Integer literal. Restrict the spelling
   --  to a positive decimal numeral while retaining the whole positive range.
   function Decimal (Text : String; Position : Literal_Position)
      return Silver_Scalar_Literals.Literal_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
       Post => Decimal'Result.Value in 0 .. 2_147_483_647
   is
      First : constant Literal_Position := Next (Text, Position);
      Number : Silver_Scalar_Literals.Literal_Result;
   begin
      if First not in Text'Range or else Text (First) not in '1' .. '9' then
         return Silver_Scalar_Literals.Invalid;
      end if;
      Number := Silver_Scalar_Literals.Read_Integer (Text, First);
      if Number.After = 0 or else Number.After > First + 10
        or else Number.Value not in 1 .. 2_147_483_647
        or else (for some I in First .. Number.After - 1 => Text (I) not in '0' .. '9')
      then return Silver_Scalar_Literals.Invalid; end if;
      return Number;
   end Decimal;

   type Worker_Prefix is record
      After : Literal_Position := 0;
      Timing : Periodic_Sites;
   end record;

   --  The next token after this prefix is the sole protected receiver.
   --  The guard reserves the runtime margin before testing the increment.
   function Read_Prefix (Text : String; Position : Literal_Position; Periodic : Boolean)
      return Worker_Prefix
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length
   is
      Result : Worker_Prefix;
      P : Literal_Position := Word (Text, Position, "is");
      Number : Silver_Scalar_Literals.Literal_Result;
   begin
      if not Periodic then
         Result.After := Word (Text, Word (Text, P, "begin"), "loop");
         return Result;
      end if;
      P := Real_Time (Text, Word (Text, Word (Text, P, "use"), "type"));
      P := Mark (Text, Word (Text, Mark (Text, P, '.'), "time"), ';');
      P := Word (Text, Mark (Text, Word (Text, P, "period"), ':'), "constant");
      P := Pair (Text, Word (Text, Mark (Text, Real_Time (Text, P), '.'), "time_span"), ':');
      Result.Timing.Milliseconds := Next (Text, Real_Time (Text, P));
      P := Word (Text, Mark (Text, Result.Timing.Milliseconds, '.'), "milliseconds");
      Number := Decimal (Text, Mark (Text, P, Character'Val (40)));
      Result.Timing.Period_MS := Natural (Number.Value);
      P := Mark (Text, Mark (Text, Number.After, ')'), ';');
      P := Real_Time (Text, Mark (Text, Word (Text, P, "next"), ':'));
      P := Pair (Text, Word (Text, Mark (Text, P, '.'), "time"), ':');
      P := Mark (Text, Word (Text, Mark (Text, Real_Time (Text, P), '.'), "clock"), ';');
      P := Word (Text, Word (Text, P, "begin"), "loop");
      P := Pair (Text, Word (Text, Word (Text, P, "if"), "next"), '<');
      P := Word (Text, Mark (Text, Real_Time (Text, P), '.'), "time_last");
      Result.Timing.Margin_Minus := Next (Text, P);
      Result.Timing.Seconds := Next (Text, Real_Time (Text, Mark (Text, Result.Timing.Margin_Minus, '-')));
      P := Word (Text, Mark (Text, Result.Timing.Seconds, '.'), "seconds");
      Number := Decimal (Text, Mark (Text, P, Character'Val (40)));
      if Number.Value /= 15_811_200 then return (others => <>); end if;
      Result.Timing.Period_Minus := Next (Text, Mark (Text, Number.After, ')'));
      P := Word (Text, Mark (Text, Result.Timing.Period_Minus, '-'), "period");
      P := Pair (Text, Word (Text, Word (Text, P, "then"), "next"), ':');
      Result.Timing.Addition := Next (Text, Word (Text, P, "next"));
      P := Mark (Text, Word (Text, Mark (Text, Result.Timing.Addition, '+'), "period"), ';');
      P := Word (Text, Word (Text, P, "delay"), "until");
      Result.After := Mark (Text, Word (Text, P, "next"), ';');
      return Result;
   end Read_Prefix;

   function Completions
     (Text : String; Start : Literal_Position; Info : Packages.Metadata;
      Declared : Topology; Periodic : Boolean := False) return Topology
   is
      Result : Topology;
      P : Literal_Position := Start;
      Item : Worker;
      Head : Worker_Prefix;
      Timed : Boolean;
   begin
      if Declared.Count = 0 or else Info.Completed /= Info.Protected_Routine_Count
        or else Info.Routine_Count /= Info.Protected_Routine_Count
        or else Info.State_Count /= Info.Protected_State_Count
        or else (Periodic and then
          (Declared.Count /= Info.Protected_Routine_Count
           or else (Declared.Count = 2 and then
             Word (Text, Info.Routines (2).Spec_First, "entry") not in Text'Range)
           or else not Unhidden (Text, (Info.Name_First, Info.Name_After))
           or else not Unhidden (Text, Info.Protected_Object)
           or else (for some I in 1 .. Declared.Count =>
             not Unhidden (Text, Declared.Items (I).Declaration))))
      then return Empty; end if;
      for I in 1 .. Declared.Count loop
         pragma Loop_Invariant (for all J in 1 .. I - 1 =>
           Result.Items (J).Target in 1 .. Info.Protected_Routine_Count);
         Item.Declaration := Declared.Items (I).Declaration;
         P := Word (Text, Word (Text, P, "task"), "body");
         Item.Completion := Identifier (Text, P);
         if not Packages.Same_Name (Text, Item.Completion, Item.Declaration) then return Empty; end if;
         --  The context applies to the whole unit, but only the procedure
         --  caller has the declarations, guard and delay. Resolve the call
         --  below before accepting this choice of prefix.
         Timed := Periodic and then Word (Text, Word (Text, Item.Completion.After, "is"), "use") /= 0;
         Head := Read_Prefix (Text, Item.Completion.After, Timed);
         Item.Timing := Head.Timing;
         Item.Object_Name := Identifier (Text, Head.After);
         if not Packages.Same_Name (Text, Item.Object_Name, Info.Protected_Object) then return Empty; end if;
         Item.Operation_Name := Identifier (Text, Mark (Text, Item.Object_Name.After, '.'));
         Item.Target := Resolve (Text, Item.Operation_Name, Info);
         if Item.Target = 0 or else Timed /= (Periodic and then Item.Target = 1) then
            return Empty;
         end if;
         P := Word (Text, Mark (Text, Item.Operation_Name.After, ';'), "end");
         if Timed then
            P := Word (Text, Mark (Text, Word (Text, P, "if"), ';'), "end");
         end if;
         P := Mark (Text, Word (Text, P, "loop"), ';');
         Item.Closing := Identifier (Text, Word (Text, P, "end"));
         if not Packages.Same_Name (Text, Item.Closing, Item.Declaration) then return Empty; end if;
         Result.Items (I) := Item;
         P := Mark (Text, Item.Closing.After, ';');
      end loop;
      if not Footer (Text, P, (Info.Name_First, Info.Name_After)) then return Empty; end if;
      Result.Count := Declared.Count;
      return Result;
   end Completions;

   function Scalar_Declarations
     (Text : String; Start : Literal_Position; Info : Packages.Metadata)
      return Topology
   is
      Unit_Name : constant Span := (Info.Name_First, Info.Name_After);
      First : constant Span := Identifier (Text, Word (Text, Start, "task"));
      Second : constant Span := Identifier (Text, Word (Text, Mark (Text, First.After, ';'), "task"));
      Result : Topology;
   begin
      if Info.Protected_Routine_Count /= 3 or else Info.Routine_Count /= 4
        or else not Allowed (Text, First, Unit_Name, Info.Protected_Object)
        or else not Allowed (Text, Second, Unit_Name, Info.Protected_Object)
        or else Packages.Same_Name (Text, First, Second)
        or else Packages.Same_Name (Text, First, Info.Routines (4).Spec_Name)
        or else Packages.Same_Name (Text, Second, Info.Routines (4).Spec_Name)
        or else not Footer (Text, Mark (Text, Second.After, ';'), Unit_Name)
      then return Empty; end if;
      Result.Count := 2;
      Result.Items (1).Declaration := First;
      Result.Items (2).Declaration := Second;
      return Result;
   end Scalar_Declarations;

   --  The ordinary completion reader has already checked the whole function
   --  including the return expression. Its scalar grammar has no strings or
   --  character literals. Skip comments and whole identifiers so that only
   --  a block body with no counted loop can supply the worker's computation.
   function Loop_Free_Block (Text : String; Item : Packages.Routine) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length
   is
      P : Literal_Position := Item.Body_First;
      Name : Span;
      Block : Boolean := False;
   begin
      if P = 0 or else Item.Body_After > Text'Last + 1 then return False; end if;
      while P < Item.Body_After loop
         pragma Loop_Invariant (P > 0);
         pragma Loop_Variant (Increases => P);
         Skip_Trivia (Text, P);
         exit when P >= Item.Body_After;
         Name := Identifier (Text, P);
         if Name.First /= 0 and then Name.After > P then
            if Name_Is (Text, Name.First, Name.After, "loop") then return False; end if;
            if Name_Is (Text, Name.First, Name.After, "begin") then Block := True; end if;
            P := Name.After;
         else
            P := P + 1;
         end if;
      end loop;
      return Block;
   end Loop_Free_Block;

   function Private_Name (Text : String; Name : Span; Info : Packages.Metadata;
                          Declared : Topology) return Boolean is
     (Allowed (Text, Name, (Info.Name_First, Info.Name_After), Info.Protected_Object)
      and then not Packages.Same_Name (Text, Name, Info.Routines (4).Spec_Name)
      and then not Packages.Same_Name (Text, Name, Declared.Items (1).Declaration)
      and then not Packages.Same_Name (Text, Name, Declared.Items (2).Declaration))
     with Global => null;

   type Scalar_Body_Result is record
      Item : Worker;
      After : Literal_Position := 0;
   end record;
   Invalid_Scalar_Body : constant Scalar_Body_Result := (others => <>);

   function Scalar_Body
     (Text : String; Start : Literal_Position; Info : Packages.Metadata;
      Declared : Topology; Index : Worker_Index) return Scalar_Body_Result
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
       Post => Scalar_Body'Result.After = 0 or else Scalar_Body'Result.Item.Target in 1 .. 2
   is
      Item : Worker;
      Sites : Scalar_Sites;
      P : Literal_Position := Word (Text, Word (Text, Start, "task"), "body");
   begin
      Item.Declaration := Declared.Items (Index).Declaration;
      Item.Completion := Identifier (Text, P);
      if not Packages.Same_Name (Text, Item.Completion, Item.Declaration) then
         return Invalid_Scalar_Body;
      end if;
      P := Word (Text, Item.Completion.After, "is");
      if Word (Text, P, "begin") /= 0 then
         Item.Target := 1;
      else
         Item.Target := 2;
         Sites.Request := Identifier (Text, P);
         P := Mark (Text, Word (Text, Mark (Text, Sites.Request.After, ':'), "integer"), ';');
         Sites.Candidate := Identifier (Text, P);
         P := Mark (Text, Word (Text, Mark (Text, Sites.Candidate.After, ':'), "integer"), ';');
         if not Private_Name (Text, Sites.Request, Info, Declared)
           or else not Private_Name (Text, Sites.Candidate, Info, Declared)
           or else Packages.Same_Name (Text, Sites.Request, Sites.Candidate)
         then return Invalid_Scalar_Body; end if;
      end if;
      P := Word (Text, Word (Text, P, "begin"), "loop");
      Item.Object_Name := Identifier (Text, P);
      Item.Operation_Name := Identifier (Text, Mark (Text, Item.Object_Name.After, '.'));
      if not Packages.Same_Name (Text, Item.Object_Name, Info.Protected_Object)
        or else not Packages.Same_Name (Text, Item.Operation_Name, Info.Routines (Item.Target).Spec_Name)
      then return Invalid_Scalar_Body; end if;
      P := Item.Operation_Name.After;
      if Item.Target = 2 then
         --  The entry's out assignment precedes the only read of Request.
         --  The full Integer result is assigned before publication. No
         --  operand can come from an earlier iteration or another object.
         Sites.Take_Actual := Identifier (Text, Mark (Text, P, Character'Val (40)));
         P := Mark (Text, Mark (Text, Sites.Take_Actual.After, ')'), ';');
         Sites.Assignment_Target := Identifier (Text, P);
         Sites.Function_Name := Identifier (Text, Pair (Text, Sites.Assignment_Target.After, ':'));
         Sites.Function_Actual := Identifier (Text, Mark (Text, Sites.Function_Name.After, Character'Val (40)));
         P := Mark (Text, Mark (Text, Sites.Function_Actual.After, ')'), ';');
         Sites.Publish_Object := Identifier (Text, P);
         Sites.Publish_Name := Identifier (Text, Mark (Text, Sites.Publish_Object.After, '.'));
         Sites.Publish_Actual := Identifier (Text, Mark (Text, Sites.Publish_Name.After, Character'Val (40)));
         P := Mark (Text, Sites.Publish_Actual.After, ')');
         if not Packages.Same_Name (Text, Sites.Take_Actual, Sites.Request)
           or else not Packages.Same_Name (Text, Sites.Assignment_Target, Sites.Candidate)
           or else not Packages.Same_Name (Text, Sites.Function_Name, Info.Routines (4).Spec_Name)
           or else not Packages.Same_Name (Text, Sites.Function_Actual, Sites.Request)
           or else not Packages.Same_Name (Text, Sites.Publish_Object, Info.Protected_Object)
           or else not Packages.Same_Name (Text, Sites.Publish_Name, Info.Routines (3).Spec_Name)
           or else not Packages.Same_Name (Text, Sites.Publish_Actual, Sites.Candidate)
         then return Invalid_Scalar_Body; end if;
         Item.Scalar := Sites;
      end if;
      P := Mark (Text, Word (Text, Word (Text, Mark (Text, P, ';'), "end"), "loop"), ';');
      Item.Closing := Identifier (Text, Word (Text, P, "end"));
      if not Packages.Same_Name (Text, Item.Closing, Item.Declaration) then
         return Invalid_Scalar_Body;
      end if;
      return (Item, Mark (Text, Item.Closing.After, ';'));
   end Scalar_Body;

   function Scalar_Completions
     (Text : String; Start : Literal_Position; Info : Packages.Metadata;
      Declared : Topology) return Topology
   is
      First, Second : Scalar_Body_Result;
   begin
      if Declared.Count /= 2 or else Info.Protected_Routine_Count /= 3
        or else Info.Routine_Count /= 4 or else Info.Completed /= 4
        or else not Loop_Free_Block (Text, Info.Routines (4))
      then return Empty; end if;
      First := Scalar_Body (Text, Start, Info, Declared, 1);
      if First.After = 0 then return Empty; end if;
      Second := Scalar_Body (Text, First.After, Info, Declared, 2);
      if Second.After = 0 or else First.Item.Target = Second.Item.Target
        or else not Footer (Text, Second.After, (Info.Name_First, Info.Name_After))
      then return Empty; end if;
      return (2, (First.Item, Second.Item));
   end Scalar_Completions;
end Silver_Static_Tasks;
