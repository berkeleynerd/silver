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

   function Completions
     (Text : String; Start : Literal_Position; Info : Packages.Metadata;
      Declared : Topology) return Topology
   is
      Result : Topology;
      P : Literal_Position := Start;
      Item : Worker;
   begin
      if Declared.Count = 0 or else Info.Completed /= Info.Protected_Routine_Count
        or else Info.Routine_Count /= Info.Protected_Routine_Count
        or else Info.State_Count /= Info.Protected_State_Count
      then return Empty; end if;
      for I in 1 .. Declared.Count loop
         pragma Loop_Invariant (for all J in 1 .. I - 1 =>
           Result.Items (J).Target in 1 .. Info.Protected_Routine_Count);
         Item.Declaration := Declared.Items (I).Declaration;
         P := Word (Text, Word (Text, P, "task"), "body");
         Item.Completion := Identifier (Text, P);
         if not Packages.Same_Name (Text, Item.Completion, Item.Declaration) then return Empty; end if;
         P := Word (Text, Word (Text, Word (Text, Item.Completion.After, "is"), "begin"), "loop");
         Item.Object_Name := Identifier (Text, P);
         if not Packages.Same_Name (Text, Item.Object_Name, Info.Protected_Object) then return Empty; end if;
         Item.Operation_Name := Identifier (Text, Mark (Text, Item.Object_Name.After, '.'));
         Item.Target := Resolve (Text, Item.Operation_Name, Info);
         if Item.Target = 0 then return Empty; end if;
         P := Word (Text, Mark (Text, Item.Operation_Name.After, ';'), "end");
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
end Silver_Static_Tasks;
