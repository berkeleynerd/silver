with Interfaces.C;
with System;
with Silver_Application_Report_Metadata;
with Silver_Application_Units;
with Silver_Libc;
with Silver_Output_Lexical;
with Silver_Platform;

package body Silver_Static_Task_Evidence with SPARK_Mode => On is
   package Metadata renames Silver_Application_Report_Metadata;
   package Packages renames Silver_Package_Bindings;
   package Tasks renames Silver_Static_Tasks;
   package Units renames Silver_Application_Units;
   use type Interfaces.C.int;
   use type System.Address;
   use type Packages.Routine_Kind;
   use type Packages.Routine_Set;

   function Bound_Worker
     (Source : String; Info : Packages.Metadata; Item : Tasks.Worker) return Boolean is
     (Packages.In_Unit (Item.Declaration, Info.Units (Units.Package_Specification))
      and then Packages.In_Unit (Item.Completion, Info.Units (Units.Package_Body))
      and then Packages.In_Unit (Item.Closing, Info.Units (Units.Package_Body))
      and then Packages.In_Unit (Item.Object_Name, Info.Units (Units.Package_Body))
      and then Packages.In_Unit (Item.Operation_Name, Info.Units (Units.Package_Body))
      and then Packages.Same_Name (Source, Item.Completion, Item.Declaration)
      and then Packages.Same_Name (Source, Item.Closing, Item.Declaration)
      and then Packages.Same_Name (Source, Item.Object_Name, Info.Protected_Object)
      and then Item.Target in 1 .. Info.Protected_Routine_Count
      and then Packages.Same_Name (Source, Item.Operation_Name, Info.Routines (Item.Target).Spec_Name))
     with Global => null;

   function Bound_Inventory
     (Source : String; Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean is
     (Packages.Complete_Metadata (Source, Info) and then Packages.Has_Main_Declaration (Source, Info)
      and then Info.Export_Count = 0 and then Info.Parameter_Count = 0
      and then Info.State_Count = Info.Protected_State_Count and then Info.State_Count > 0
      and then Info.Routine_Count = Info.Protected_Routine_Count
      and then Info.Routine_Count in 1 .. Workers.Count
      and then not Info.Main_Acquires_Protected and then Info.Main_Direct_Callees = Packages.Empty_Routine_Set
      and then (for all I in 1 .. Workers.Count => Bound_Worker (Source, Info, Workers.Items (I)))
      and then (for all R in 1 .. Info.Routine_Count =>
        Info.Routines (R).Kind = Packages.Procedure_Routine and then Info.Routines (R).Count = 0
        and then (for some I in 1 .. Workers.Count => Workers.Items (I).Target = R)))
     with Global => null;

   function Spelling (Source : String; Name : Packages.Name_Span) return String
     with Global => null,
       Post => Spelling'Result'First = 1 and then Spelling'Result'Length <= Packages.Max_Source_Length
         and then (if Packages.Valid_Name (Source, Name) then
           Spelling'Result = Metadata.Folded (Source (Name.First .. Name.After - 1))
           else Spelling'Result'Length = 0);
   function Spelling (Source : String; Name : Packages.Name_Span) return String is
   begin
      if not Packages.Valid_Name (Source, Name) then return ""; end if;
      declare
         Result : constant String (1 .. Name.After - Name.First) :=
           Metadata.Folded (Source (Name.First .. Name.After - 1));
      begin
         return Result;
      end;
   end Spelling;

   function Bounded (Name : String) return Boolean is
     (Name'First = 1 and then Name'Length <= Packages.Max_Source_Length)
     with Global => null;

   --  The operation table uses the nullary procedure representation for
   --  both actions. Read the introducer at the original declaration.
   function Uses_Entry (Source : String; Info : Packages.Metadata) return Boolean
     with Global => null
   is
      use Silver_Output_Lexical;
      Position : constant Literal_Position := Info.Routines (2).Spec_First;
      First, After : Cursor;
      Found : Boolean;
   begin
      if Info.Protected_Routine_Count /= 2 or else Source'First /= 1
        or else Source'Length not in 1 .. Packages.Max_Source_Length
        or else Position not in 1 .. Source'Last + 1
      then return False; end if;
      First := Position;
      Skip_Trivia (Source, First);
      After := First;
      Match_Identifier (Source, After, Found);
      return Found and then After > First and then Name_Is (Source, First, After, "entry");
   end Uses_Entry;

   --  Every expanded name uses disjoint identifiers in the shared source
   --  budget, plus GNAT's separators and suffixes. The release also fits
   --  one word. An overlong field cannot match its retained prefix.
   Max_Word : constant Positive := Packages.Max_Source_Length + 16;
   type Word is record
      Data : String (1 .. Max_Word) := (others => ' ');
      Last : Natural range 0 .. Max_Word := 0;
      Long : Boolean := False;
   end record;

   function Matches (Item : Word; Value : String) return Boolean is
     (not Item.Long and then Item.Data (1 .. Item.Last) = Value)
     with Global => null;

   --  Five permanent fields suffice for the direct and locking graph.
   --  Reuse the sixth for each subsequent word of EK_GLOBALS. Capture
   --  the entity kind and the unique ENTRY_CALLS suffix without a limit
   --  on the width or number of intermediate fields.
   type Tail_Step is (Need_Kind, Find_Calls, Need_Count, Need_Target,
                      Need_Suspends, Need_Zero, Need_Accesses, Need_Last, Done, Invalid);
   type Globals_Tail is record
      Step : Tail_Step := Need_Kind;
      Entity, Target : Word;
      One : Boolean := False;
   end record;
   type Word_Array is array (1 .. 6) of Word;
   type Line is record
      Fields : Word_Array;
      Count : Natural range 0 .. Word_Array'Last := 0;
      Tail : Globals_Tail;
      In_Word, Absolute_Dependency : Boolean := False;
   end record;

   procedure Tail_Word (Tail : in out Globals_Tail; Item : Word) with Global => null is
   begin
      case Tail.Step is
         when Need_Kind =>
            Tail.Entity := Item;
            Tail.Step := Find_Calls;
         when Find_Calls =>
            if Matches (Item, "ENTRY_CALLS") then Tail.Step := Need_Count; end if;
         when Need_Count =>
            Tail.One := Matches (Item, "1");
            Tail.Step := (if Tail.One then Need_Target
                          elsif Matches (Item, "0") then Need_Suspends else Invalid);
         when Need_Target =>
            Tail.Target := Item;
            Tail.Step := Need_Suspends;
         when Need_Suspends =>
            Tail.Step := (if Matches (Item, "SUSPENDS_ON") then Need_Zero else Invalid);
         when Need_Zero =>
            Tail.Step := (if Matches (Item, "0") then Need_Accesses else Invalid);
         when Need_Accesses =>
            Tail.Step := (if Matches (Item, "UNSYNCH_ACCESSES") then Need_Last else Invalid);
         when Need_Last =>
            Tail.Step := (if Matches (Item, "0") then Done else Invalid);
         when Done | Invalid =>
            Tail.Step := Invalid;
      end case;
   end Tail_Word;

   procedure Append (Row : in out Line; C : Character) with Global => null is
   begin
      if not Row.In_Word then
         Row.In_Word := True;
         if Row.Count < Word_Array'Last then Row.Count := Row.Count + 1; end if;
         Row.Fields (Row.Count).Last := 0;
         Row.Fields (Row.Count).Long := False;
      end if;
      if Row.Count = 0 then return; end if;
      --  Only an absolute configuration dependency can contain high bytes.
      --  Its path may be quoted and contain spaces.
      if Row.Count = 2 and then C = '/' and then Matches (Row.Fields (1), "D")
        and then (Row.Fields (2).Last = 0
          or else (Row.Fields (2).Last = 1 and then Row.Fields (2).Data (1) = '"'))
      then
         Row.Absolute_Dependency := True;
      end if;
      declare
         Index : constant Positive := Row.Count;
         Item : Word renames Row.Fields (Index);
      begin
         if Item.Last = Max_Word then
            Item.Long := True;
         else
            Item.Last := Item.Last + 1;
            Item.Data (Item.Last) := C;
         end if;
      end;
   end Append;

   Version_Prefix : constant String := "16.1.";
   Patch_First : constant Positive := Version_Prefix'Last + 1;
   function Supported (Item : Word) return Boolean is
     (not Item.Long and then Item.Last >= Patch_First
      and then Item.Data (Version_Prefix'Range) = Version_Prefix
      and then (Item.Last = Patch_First or else Item.Data (Patch_First) /= '0')
      and then (for all I in Patch_First .. Item.Last => Item.Data (I) in '0' .. '9'))
     with Global => null;

   subtype Hash is String (1 .. 8);
   type Section is (Need_Body, Need_Spec, Need_Dependency, Need_Version, Graph, Finished);
   type Worker_Set is array (Tasks.Worker_Index) of Boolean;
   type Entry_Item is (Queue, Unit_Globals, Procedure_Globals, Entry_Globals, First_Worker, Second_Worker);
   type Entry_Set is array (Entry_Item) of Boolean;
   type Parser is record
      Good : Boolean := True;
      Part : Section := Need_Body;
      Spec_Hash : Hash := (others => ' ');
      Release : Word;
      Root, Singleton : Boolean := False;
      Actions : Packages.Routine_Set := Packages.Empty_Routine_Set;
      Instances, Calls, Locks : Worker_Set := (others => False);
      Seen : Entry_Set := (others => False);
   end record;

   --  U identifies each physical unit. The selected D record supplies
   --  the common specification checksum, including in Main's ALI.
   procedure Header_Row
     (State : in out Parser; Row : Line; Main : Boolean; Stem, Unit_Name : String)
     with Global => null, Pre => Row.Count > 0 and then Bounded (Stem) and then Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
   begin
      if Matches (F (1), "U") then
         if State.Part = Need_Body then
            State.Good := Row.Count >= 4
              and then Matches (F (2), (if Main then "main" else Unit_Name) & "%b")
              and then Matches (F (3), (if Main then "main.adb" else Stem & ".adb"));
            State.Part := (if Main then Need_Dependency else Need_Spec);
         else
            State.Good := State.Part = Need_Spec and then Row.Count >= 4
              and then Matches (F (2), Unit_Name & "%s") and then Matches (F (3), Stem & ".ads");
            State.Part := Need_Dependency;
         end if;
      elsif Matches (F (1), "D") then
         if Row.Count < 2 then
            State.Good := False;
         elsif Matches (F (2), Stem & ".ads") then
            State.Good := State.Part = Need_Dependency and then Row.Count = 5
              and then not F (4).Long and then F (4).Last = Hash'Length
              and then (for all I in Hash'Range => F (4).Data (I) in '0' .. '9' | 'a' .. 'f' | 'A' .. 'F')
              and then Matches (F (5), Unit_Name & "%s");
            State.Spec_Hash := F (4).Data (Hash'Range);
            State.Part := Need_Version;
         end if;
      elsif Matches (F (1), "QQ") then
         State.Good := State.Part = Need_Version and then Row.Count = 4
           and then Matches (F (2), "SPARKVERSION") and then Matches (F (3), "FSF")
           and then Supported (F (4));
         State.Release := F (4);
         State.Part := Graph;
      elsif Matches (F (1), "GG") then
         State.Good := False;
      end if;
   end Header_Row;

   function Required (Item : Entry_Item; Main, Has_Entry : Boolean) return Boolean is
     (Has_Entry and then (not Main or else Item = Unit_Globals))
     with Global => null;

   --  The producer uses the anonymous type for direct calls and locking,
   --  but the object itself for the queue and the worker's entry call.
   --  Zero is the producer's queue operand, not a bound on live callers.
   function Entry_Match
     (Item : Entry_Item; Row : Line; Main : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
      Object_Name : constant String := Unit_Name & "__" & Spelling (Source, Info.Protected_Object);
      Entry_Name : constant String := Object_Name & "__" & Spelling (Source, Info.Routines (2).Spec_Name);
   begin
      if Item = Queue then
         return Row.Count = 4 and then Matches (F (2), "EK_MAX_QUEUE_LENGTH")
           and then Matches (F (3), Entry_Name) and then Matches (F (4), "0");
      elsif Row.Count /= 6 or else not Matches (F (2), "EK_GLOBALS")
        or else not Matches (F (4), "local") or else not Matches (F (5), "FALSE")
        or else Row.Tail.Step /= Done
      then
         return False;
      elsif Item = Unit_Globals then
         return Matches (F (3), (if Main then "main" else Unit_Name))
           and then Matches (Row.Tail.Entity, (if Main then "E_PROCEDURE" else "E_PACKAGE"))
           and then not Row.Tail.One;
      elsif Item in Procedure_Globals | Entry_Globals then
         declare
            R : constant Packages.Routine_Index := (if Item = Procedure_Globals then 1 else 2);
         begin
            return Matches (F (3), Object_Name & "T__" & Spelling (Source, Info.Routines (R).Spec_Name))
              and then Matches (Row.Tail.Entity, (if R = 1 then "E_PROCEDURE" else "E_ENTRY"))
              and then not Row.Tail.One;
         end;
      else
         declare
            I : constant Tasks.Worker_Index := (if Item = First_Worker then 1 else 2);
            Worker_Name : constant String := Unit_Name & "__" & Spelling (Source, Workers.Items (I).Declaration);
         begin
            return Matches (F (3), Worker_Name & "TK") and then Matches (Row.Tail.Entity, "E_TASK_TYPE")
              and then Row.Tail.One = (Workers.Items (I).Target = 2)
              and then (not Row.Tail.One or else Matches (Row.Tail.Target, Entry_Name));
         end;
      end if;
   end Entry_Match;

   type Worker_Row is (Instance, Direct, Locking);

   procedure Graph_Row
     (State : in out Parser; Row : Line; Main, Has_Entry : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology)
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
      Object_Name : constant String := Unit_Name & "__" & Spelling (Source, Info.Protected_Object);
      Kind : Worker_Row;
   begin
      if Row.Count < 2 or else not Matches (F (1), "GG") then
         State.Good := False;
         return;
      elsif Matches (F (2), "EK_END_MARKER") then
         State.Good := Row.Count = 2;
         State.Part := Finished;
         return;
      elsif Matches (F (2), "EK_MAX_QUEUE_LENGTH")
        or else (Has_Entry and then Matches (F (2), "EK_GLOBALS"))
      then
         for Item in Entry_Item loop
            if Required (Item, Main, Has_Entry)
              and then Entry_Match (Item, Row, Main, Source, Unit_Name, Info, Workers)
            then
               State.Good := not State.Seen (Item);
               State.Seen (Item) := True;
               return;
            end if;
         end loop;
         State.Good := False;
         return;
      elsif Matches (F (2), "EK_PROTECTED_INSTANCE") then
         State.Good := not Main and then not State.Singleton and then Row.Count = 4
           and then Matches (F (3), Object_Name) and then Matches (F (4), "DEFAULT_PRIO");
         State.Singleton := True;
         return;
      elsif Matches (F (2), "EK_DIRECT_CALLS") then
         --  Only the unit root and the actions have empty direct sets.
         if Row.Count = 4 then
            if Matches (F (3), (if Main then "main" else Unit_Name)) then
               State.Good := not State.Root and then Matches (F (4), "0");
               State.Root := True;
               return;
            elsif not Main then
               for R in 1 .. Info.Protected_Routine_Count loop
                  if Matches (F (3), Object_Name & "T__" & Spelling (Source, Info.Routines (R).Spec_Name)) then
                     State.Good := not State.Actions (R) and then Matches (F (4), "0");
                     State.Actions (R) := True;
                     return;
                  end if;
               end loop;
            end if;
            State.Good := False;
            return;
         end if;
         Kind := Direct;
      elsif Matches (F (2), "EK_TASK_INSTANCE") then
         Kind := Instance;
      elsif Matches (F (2), "EK_LOCKING_CALL") then
         Kind := Locking;
      else
         --  Other analyses include scope references to the package's
         --  tasks even in Main. They contribute no owners or edges.
         return;
      end if;

      if Main or else Row.Count /= 5 then State.Good := False; return; end if;
      for I in 1 .. Workers.Count loop
         declare
            Item : constant Tasks.Worker := Workers.Items (I);
            Worker_Name : constant String := Unit_Name & "__" & Spelling (Source, Item.Declaration);
            --  Bound_Worker checks the spelling at this call site against
            --  the resolved operation declaration before either ALI is read.
            Target : constant String := Object_Name & "T__" & Spelling (Source, Item.Operation_Name);
         begin
            if Matches (F (3), Worker_Name & "TK") then
               case Kind is
                  when Instance =>
                     State.Good := not State.Instances (I)
                       and then Matches (F (4), Worker_Name) and then Matches (F (5), "1");
                     State.Instances (I) := True;
                  when Direct =>
                     State.Good := not State.Calls (I)
                       and then Matches (F (4), "1") and then Matches (F (5), Target);
                     State.Calls (I) := True;
                  when Locking =>
                     State.Good := State.Calls (I) and then not State.Locks (I)
                       and then Matches (F (4), Object_Name) and then Matches (F (5), Target);
                     State.Locks (I) := True;
               end case;
               return;
            end if;
         end;
      end loop;
      State.Good := False;
   end Graph_Row;

   function Covered
     (State : Parser; Main, Has_Entry : Boolean; Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean is
     (State.Part = Finished and then State.Root and then State.Singleton = (not Main)
      and then (for all Item in Entry_Item => State.Seen (Item) = Required (Item, Main, Has_Entry))
      and then (for all R in Packages.Routine_Index =>
        State.Actions (R) = (not Main and then R <= Info.Protected_Routine_Count))
      and then (for all I in Tasks.Worker_Index =>
        State.Instances (I) = (not Main and then I <= Workers.Count)
        and then State.Calls (I) = State.Instances (I)
        and then State.Locks (I) = State.Instances (I)))
     with Global => null;

   procedure Read_Unit
     (Final, Phase_One : String; Main : Boolean; Source, Stem, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology;
      Spec_Checksum : out Hash; Release : out Word; Good : out Boolean)
     with Global => (In_Out => Ada.Text_IO.File_System),
       Pre => Silver_Platform.Valid_Path (Final) and then Silver_Platform.Valid_Path (Phase_One)
         and then Bounded (Stem) and then Bounded (Unit_Name)
   is
      use Silver_Libc;
      Has_Entry : constant Boolean := Uses_Entry (Source, Info);
      Left, Right : System.Address;
      State : Parser;
      Row : Line;
      A, B : Interfaces.C.int;
      C : Character := ASCII.NUL;
      EOF : Boolean := False;
   begin
      Left := C_Open (Interfaces.C.To_C (Final), Interfaces.C.To_C ("rb"));
      Right := C_Open (Interfaces.C.To_C (Phase_One), Interfaces.C.To_C ("rb"));
      State.Good := Left /= System.Null_Address and then Right /= System.Null_Address;
      while State.Good and then not EOF loop
         A := C_Get (Left); B := C_Get (Right);
         if A /= B then
            State.Good := False;
         elsif A < 0 then
            A := C_Error (Left); B := C_Error (Right);
            EOF := True;
            State.Good := A = 0 and then B = 0;
         elsif A = 0 or else A > 255 or else (A > 127 and then not Row.Absolute_Dependency) then
            State.Good := False;
         else
            C := Character'Val (A);
         end if;
         if State.Good then
            if EOF or else C in ' ' | ASCII.HT | ASCII.CR | ASCII.LF then
               if Row.In_Word and then Row.Count = 6 then Tail_Word (Row.Tail, Row.Fields (6)); end if;
               Row.In_Word := False;
            else
               Append (Row, C);
            end if;
         end if;
         if State.Good and then (EOF or else C = ASCII.LF) and then Row.Count > 0 then
            case State.Part is
               when Need_Body .. Need_Version => Header_Row (State, Row, Main, Stem, Unit_Name);
               when Graph => Graph_Row (State, Row, Main, Has_Entry, Source, Unit_Name, Info, Workers);
               when Finished => State.Good := False;
            end case;
            Row.Count := 0;
            Row.Absolute_Dependency := False;
            Row.Tail.Step := Need_Kind;
         end if;
      end loop;
      if Left /= System.Null_Address then A := C_Close (Left); State.Good := State.Good and then A = 0; end if;
      if Right /= System.Null_Address then B := C_Close (Right); State.Good := State.Good and then B = 0; end if;
      Spec_Checksum := State.Spec_Hash;
      Release := State.Release;
      Good := State.Good and then EOF and then Covered (State, Main, Has_Entry, Info, Workers);
   end Read_Unit;

   procedure Assess
     (Report_Directory, Package_Stem, Source : String;
      Info : Silver_Package_Bindings.Metadata; Workers : Silver_Static_Tasks.Topology;
      Complete : out Boolean)
   is
   begin
      Complete := False;
      if not Bound_Inventory (Source, Info, Workers)
        or else not Silver_Platform.Valid_Path (Report_Directory)
        or else Package_Stem'Length not in 1 .. Metadata.Max_Package_Stem_Length
      then return; end if;
      declare
         Directory : constant String (1 .. Report_Directory'Length) := Report_Directory;
         Stem : constant String (1 .. Package_Stem'Length) := Package_Stem;
         Unit_Name : constant String := Spelling (Source, (Info.Name_First, Info.Name_After));
         Main : constant String := Directory & "/main~1.ali";
         Main_Phase_One : constant String := Directory & "/phase1/main~1.ali";
         Unit_File : constant String := Directory & "/" & Stem & "~1.ali";
         Unit_Phase_One : constant String := Directory & "/phase1/" & Stem & "~1.ali";
         Main_Checksum, Unit_Checksum : Hash;
         Main_Release, Unit_Release : Word;
         Good : Boolean;
      begin
         if Stem = Metadata.Package_Stem (Unit_Name)
           and then Silver_Platform.Valid_Path (Main) and then Silver_Platform.Valid_Path (Main_Phase_One)
           and then Silver_Platform.Valid_Path (Unit_File) and then Silver_Platform.Valid_Path (Unit_Phase_One)
         then
            Read_Unit (Main, Main_Phase_One, True, Source, Stem, Unit_Name, Info, Workers,
                       Main_Checksum, Main_Release, Good);
            if Good then
               Read_Unit (Unit_File, Unit_Phase_One, False, Source, Stem, Unit_Name, Info, Workers,
                          Unit_Checksum, Unit_Release, Good);
               Complete := Good and then Main_Checksum = Unit_Checksum
                 and then Main_Release.Data (1 .. Main_Release.Last) = Unit_Release.Data (1 .. Unit_Release.Last);
            end if;
         end if;
      end;
   end Assess;
end Silver_Static_Task_Evidence;
