with Interfaces.C;
with System;
with Silver_Application_Report_Metadata;
with Silver_Application_Units;
with Silver_Libc;
with Silver_Output_Lexical;
with Silver_Platform;
with Silver_Static_Task_Reports;

package body Silver_Static_Task_Evidence with SPARK_Mode => On is
   package Metadata renames Silver_Application_Report_Metadata;
   package Packages renames Silver_Package_Bindings;
   package Tasks renames Silver_Static_Tasks;
   package Units renames Silver_Application_Units;
   use type Interfaces.C.int;
   use type System.Address;
   use type Packages.Routine_Kind;
   use type Packages.Routine_Set;
   use type Packages.State_Set;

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
     (if Info.Protected_Routine_Count = 3 then
        Packages.Complete_Metadata (Source, Info) and then Packages.Has_Main_Declaration (Source, Info)
        and then Info.Export_Count = 0 and then Info.Parameter_Count = 3
        and then Info.State_Count > 0 and then Workers.Count = 2
        and then Info.Routines (4).May_Read = Packages.Empty_State_Set
        and then Info.Routines (4).May_Write = Packages.Empty_State_Set
        and then Silver_Static_Task_Reports.Valid
          (Source, (Metadata.For_Package (Info) with delta Workers => Workers),
           Metadata.Owned_Functions (Info), Metadata.Owned_Procedures (Info))
      else Packages.Complete_Metadata (Source, Info) and then Packages.Has_Main_Declaration (Source, Info)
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

   --  The longest selected row is the 56-field package EK_GLOBALS
   --  for the scalar worker. Saturate one past it. Continue feeding
   --  the entry scanner even after saturation.
   type Tail_Step is (Need_Kind, Find_Calls, Need_Count, Need_Target,
                      Need_Suspends, Need_Zero, Need_Accesses, Need_Last, Done, Invalid);
   type Globals_Tail is record
      Step : Tail_Step := Need_Kind;
      Entity, Target : Word;
      One : Boolean := False;
   end record;
   type Word_Array is array (1 .. 57) of Word;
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
   type Periodic_Item is
     (Unit_Proof, Action_Proof, Worker_Instance, Worker_Calls, Worker_Proof, Worker_Lock,
      Worker_Effects, Remote_States, Initialized_States, Volatiles, Synchronized_Objects,
      Entry_Proof, Consumer_Instance, Consumer_Calls, Consumer_Proof, Consumer_Lock,
      Consumer_Effects, Mailbox_Sync);
   type Periodic_Set is array (Periodic_Item) of Boolean;
   --  Per-owner row order is independent of declaration order. Only
   --  tasks have instance and locking records.
   type Scalar_Owner is
     (Unit_Root, Feed_Action, Take_Action, Publish_Action, Helper, First_Task, Second_Task);
   type Scalar_Step is (No_Rows, Instanced, Called, Dependencies, Locked, Analyzed);
   type Scalar_Progress is array (Scalar_Owner) of Scalar_Step;
   type Scalar_Graph is record
      Progress : Scalar_Progress := (others => No_Rows);
      Singleton, Queue, Volatiles, Synchronized_Objects : Boolean := False;
   end record;
   type Parser is record
      Good : Boolean := True;
      Part : Section := Need_Body;
      Spec_Hash : Hash := (others => ' ');
      Release : Word;
      Root, Singleton : Boolean := False;
      Actions : Packages.Routine_Set := Packages.Empty_Routine_Set;
      Instances, Calls, Locks : Worker_Set := (others => False);
      Seen : Entry_Set := (others => False);
      Timing : Periodic_Set := (others => False);
      Scalar : Scalar_Graph;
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
      elsif Row.Count < 6 or else not Matches (F (2), "EK_GLOBALS")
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

   function Periodic (Workers : Tasks.Topology) return Boolean is
     ((Workers.Count >= 1 and then Workers.Items (1).Timing.Period_MS > 0)
      or else (Workers.Count = 2 and then Workers.Items (2).Timing.Period_MS > 0))
     with Global => null;

   function Producer (Workers : Tasks.Topology) return Tasks.Worker_Index is
     (if Workers.Items (1).Timing.Period_MS > 0 then 1 else 2)
     with Global => null;

   function Consumer (Workers : Tasks.Topology) return Tasks.Worker_Index is
     (if Producer (Workers) = 1 then 2 else 1)
     with Global => null;

   function Aligned (Workers : Tasks.Topology; Has_Entry : Boolean) return Boolean is
     (Workers.Items (Producer (Workers)).Target = 1
      and then (if Has_Entry then
        Workers.Count = 2 and then Workers.Items (Consumer (Workers)).Target = 2
        and then Workers.Items (Consumer (Workers)).Timing.Period_MS = 0
        else Workers.Count = 1))
     with Global => null;

   function Timing_Required (Item : Periodic_Item; Main, Has_Entry : Boolean) return Boolean is
     (if Main then Item = Unit_Proof
      elsif Item = Synchronized_Objects then not Has_Entry
      elsif Item in Entry_Proof .. Mailbox_Sync then Has_Entry
      else True)
     with Global => null;

   --  GNAT emits sets of callees, inputs and synchronized objects. Check
   --  each expected member and the exact cardinality without relying on
   --  the order of iteration over a set.
   function Timing_Match
     (Item : Periodic_Item; Row : Line; Main : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
      Object_Name : constant String := Unit_Name & "__" & Spelling (Source, Info.Protected_Object);
      Action_Name : constant String := Object_Name & "T__" & Spelling (Source, Info.Routines (1).Spec_Name);
      Worker_Name : constant String := Unit_Name & "__" & Spelling (Source, Workers.Items (Producer (Workers)).Declaration);
      Peer_Name : constant String := Unit_Name & "__" & Spelling (Source, Workers.Items (Consumer (Workers)).Declaration);
      Entry_Action : constant String := Object_Name & "T__" & Spelling (Source, Info.Routines (2).Spec_Name);
      Entry_Name : constant String := Object_Name & "__" & Spelling (Source, Info.Routines (2).Spec_Name);
   begin
      case Item is
         when Unit_Proof =>
            return Row.Count = 4
              and then Matches (F (2), "EK_PROOF_DEPENDENCIES")
              and then Matches (F (3), (if Main then "main" else Unit_Name))
              and then Matches (F (4), "0");
         when Action_Proof =>
            return Row.Count = 4
              and then Matches (F (2), "EK_PROOF_DEPENDENCIES")
              and then Matches (F (3), Action_Name)
              and then Matches (F (4), "0");
         when Worker_Instance =>
            return Row.Count = 5
              and then Matches (F (2), "EK_TASK_INSTANCE")
              and then Matches (F (3), Worker_Name & "TK")
              and then Matches (F (4), Worker_Name)
              and then Matches (F (5), "1");
         when Worker_Calls =>
            return Row.Count = 10
              and then Matches (F (2), "EK_DIRECT_CALLS")
              and then Matches (F (3), Worker_Name & "TK")
              and then Matches (F (4), "6")
              and then (for some J in 5 .. 10 => Matches (F (J), Action_Name))
              and then (for some J in 5 .. 10 => Matches (F (J), "ada___ada__real_time__clock"))
              and then (for some J in 5 .. 10 => Matches (F (J), "ada___ada__real_time__Oadd"))
              and then (for some J in 5 .. 10 => Matches (F (J), "ada___ada__real_time__Osubtract"))
              and then (for some J in 5 .. 10 => Matches (F (J), "ada___ada__real_time__milliseconds"))
              and then (for some J in 5 .. 10 => Matches (F (J), "ada___ada__real_time__seconds"));
         when Worker_Proof =>
            return Row.Count = 5
              and then Matches (F (2), "EK_PROOF_DEPENDENCIES")
              and then Matches (F (3), Worker_Name & "TK")
              and then Matches (F (4), "1")
              and then Matches (F (5), "ada___ada__real_time__milliseconds");
         when Worker_Lock =>
            return Row.Count = 5
              and then Matches (F (2), "EK_LOCKING_CALL")
              and then Matches (F (3), Worker_Name & "TK")
              and then Matches (F (4), Object_Name)
              and then Matches (F (5), Action_Name);
         when Worker_Effects =>
            return Row.Count = 39
              and then Matches (F (2), "EK_GLOBALS")
              and then Matches (F (3), Worker_Name & "TK")
              and then Matches (F (4), "local")
              and then Matches (F (5), "FALSE")
              and then Matches (F (6), "E_TASK_TYPE")
              and then Matches (F (7), "ORIGIN_FLOW")
              and then Matches (F (8), "1")
              and then Matches (F (9), Unit_Name)
              and then Matches (F (10), "proper_proof_in")
              and then Matches (F (11), "0")
              and then Matches (F (12), "proper_input")
              and then Matches (F (13), "2")
              and then (for some J in 14 .. 15 => Matches (F (J), Object_Name))
              and then (for some J in 14 .. 15 => Matches (F (J), "ada___ada__real_time__clock_time"))
              and then Matches (F (16), "proper_output")
              and then Matches (F (17), "1")
              and then Matches (F (18), Object_Name)
              and then Matches (F (19), "refined_proof_in")
              and then Matches (F (20), "0")
              and then Matches (F (21), "refined_input")
              and then Matches (F (22), "2")
              and then (for some J in 23 .. 24 => Matches (F (J), Object_Name))
              and then (for some J in 23 .. 24 => Matches (F (J), "ada___ada__real_time__clock_time"))
              and then Matches (F (25), "refined_output")
              and then Matches (F (26), "1")
              and then Matches (F (27), Object_Name)
              and then Matches (F (28), "calls_proof")
              and then Matches (F (29), "0")
              and then Matches (F (30), "calls")
              and then Matches (F (31), "0")
              and then Matches (F (32), "calls_conditional")
              and then Matches (F (33), "0")
              and then Matches (F (34), "ENTRY_CALLS")
              and then Matches (F (35), "0")
              and then Matches (F (36), "SUSPENDS_ON")
              and then Matches (F (37), "0")
              and then Matches (F (38), "UNSYNCH_ACCESSES")
              and then Matches (F (39), "0");
         when Remote_States =>
            return Row.Count = 4
              and then Matches (F (2), "EK_REMOTE_STATES")
              and then Matches (F (3), "1")
              and then Matches (F (4), "ada___ada__real_time__clock_time");
         when Initialized_States =>
            return Row.Count = 4
              and then Matches (F (2), "EK_PREDEF_INIT_ENTITIES")
              and then Matches (F (3), "1")
              and then Matches (F (4), "ada___ada__real_time__clock_time");
         when Volatiles =>
            return Row.Count = 14
              and then Matches (F (2), "EK_VOLATILES")
              and then Matches (F (3), "AR")
              and then Matches (F (4), "2")
              and then (for some J in 5 .. 6 => Matches (F (J), Object_Name))
              and then (for some J in 5 .. 6 => Matches (F (J), "ada___ada__real_time__clock_time"))
              and then Matches (F (7), "AW")
              and then Matches (F (8), "2")
              and then (for some J in 9 .. 10 => Matches (F (J), Object_Name))
              and then (for some J in 9 .. 10 => Matches (F (J), "ada___ada__real_time__clock_time"))
              and then Matches (F (11), "ER")
              and then Matches (F (12), "0")
              and then Matches (F (13), "EW")
              and then Matches (F (14), "0");
         when Synchronized_Objects =>
            return Row.Count = 6
              and then Matches (F (2), "EK_SYNCHRONIZED")
              and then Matches (F (3), "3")
              and then (for some J in 4 .. 6 => Matches (F (J), Object_Name))
              and then (for some J in 4 .. 6 => Matches (F (J), Worker_Name))
              and then (for some J in 4 .. 6 => Matches (F (J), "ada___ada__real_time__clock_time"));
         when Entry_Proof =>
            return Row.Count = 4
              and then Matches (F (2), "EK_PROOF_DEPENDENCIES")
              and then Matches (F (3), Entry_Action)
              and then Matches (F (4), "0");
         when Consumer_Instance =>
            return Row.Count = 5
              and then Matches (F (2), "EK_TASK_INSTANCE")
              and then Matches (F (3), Peer_Name & "TK")
              and then Matches (F (4), Peer_Name)
              and then Matches (F (5), "1");
         when Consumer_Calls =>
            return Row.Count = 5
              and then Matches (F (2), "EK_DIRECT_CALLS")
              and then Matches (F (3), Peer_Name & "TK")
              and then Matches (F (4), "1")
              and then Matches (F (5), Entry_Action);
         when Consumer_Proof =>
            return Row.Count = 4
              and then Matches (F (2), "EK_PROOF_DEPENDENCIES")
              and then Matches (F (3), Peer_Name & "TK")
              and then Matches (F (4), "0");
         when Consumer_Lock =>
            return Row.Count = 5
              and then Matches (F (2), "EK_LOCKING_CALL")
              and then Matches (F (3), Peer_Name & "TK")
              and then Matches (F (4), Object_Name)
              and then Matches (F (5), Entry_Action);
         when Consumer_Effects =>
            return Row.Count = 38
              and then Matches (F (2), "EK_GLOBALS")
              and then Matches (F (3), Peer_Name & "TK")
              and then Matches (F (4), "local")
              and then Matches (F (5), "FALSE")
              and then Matches (F (6), "E_TASK_TYPE")
              and then Matches (F (7), "ORIGIN_FLOW")
              and then Matches (F (8), "1")
              and then Matches (F (9), Unit_Name)
              and then Matches (F (10), "proper_proof_in")
              and then Matches (F (11), "0")
              and then Matches (F (12), "proper_input")
              and then Matches (F (13), "1")
              and then Matches (F (14), Object_Name)
              and then Matches (F (15), "proper_output")
              and then Matches (F (16), "1")
              and then Matches (F (17), Object_Name)
              and then Matches (F (18), "refined_proof_in")
              and then Matches (F (19), "0")
              and then Matches (F (20), "refined_input")
              and then Matches (F (21), "1")
              and then Matches (F (22), Object_Name)
              and then Matches (F (23), "refined_output")
              and then Matches (F (24), "1")
              and then Matches (F (25), Object_Name)
              and then Matches (F (26), "calls_proof")
              and then Matches (F (27), "0")
              and then Matches (F (28), "calls")
              and then Matches (F (29), "0")
              and then Matches (F (30), "calls_conditional")
              and then Matches (F (31), "0")
              and then Matches (F (32), "ENTRY_CALLS")
              and then Matches (F (33), "1")
              and then Matches (F (34), Entry_Name)
              and then Matches (F (35), "SUSPENDS_ON")
              and then Matches (F (36), "0")
              and then Matches (F (37), "UNSYNCH_ACCESSES")
              and then Matches (F (38), "0");
         when Mailbox_Sync =>
            return Row.Count = 7
              and then Matches (F (2), "EK_SYNCHRONIZED")
              and then Matches (F (3), "4")
              and then (for some J in 4 .. 7 => Matches (F (J), Object_Name))
              and then (for some J in 4 .. 7 => Matches (F (J), Worker_Name))
              and then (for some J in 4 .. 7 => Matches (F (J), Peer_Name))
              and then (for some J in 4 .. 7 => Matches (F (J), "ada___ada__real_time__clock_time"));
      end case;
   end Timing_Match;

   function In_Order (Item : Periodic_Item; Seen : Periodic_Set) return Boolean is
     (case Item is
         when Worker_Calls => Seen (Worker_Instance),
         when Worker_Proof => Seen (Worker_Calls),
         when Worker_Lock => Seen (Worker_Proof),
         when Worker_Effects => Seen (Worker_Lock),
         when Consumer_Calls => Seen (Consumer_Instance),
         when Consumer_Proof => Seen (Consumer_Calls),
         when Consumer_Lock => Seen (Consumer_Proof),
         when Consumer_Effects => Seen (Consumer_Lock),
         when others => True)
     with Global => null;

   procedure Check_Timing
     (State : in out Parser; Row : Line; Main, Has_Entry : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology)
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
   begin
      if Row.Count >= 2 and then Matches (F (1), "GG") and then
        (Matches (F (2), "EK_TASK_INSTANCE")
         or else (Matches (F (2), "EK_DIRECT_CALLS") and then Row.Count /= 4)
         or else Matches (F (2), "EK_PROOF_DEPENDENCIES")
         or else Matches (F (2), "EK_LOCKING_CALL")
         or else (Matches (F (2), "EK_GLOBALS") and then
           ((Row.Count >= 6 and then Matches (F (6), "E_TASK_TYPE"))
            or else (Row.Count >= 3 and then
              (Matches (F (3), Unit_Name & "__" & Spelling (Source, Workers.Items (Producer (Workers)).Declaration) & "TK")
               or else (Has_Entry and then Matches (F (3),
                 Unit_Name & "__" & Spelling (Source, Workers.Items (Consumer (Workers)).Declaration) & "TK"))))))
         or else Matches (F (2), "EK_REMOTE_STATES")
         or else Matches (F (2), "EK_PREDEF_INIT_ENTITIES")
         or else Matches (F (2), "EK_VOLATILES")
         or else Matches (F (2), "EK_SYNCHRONIZED"))
      then
         if not Aligned (Workers, Has_Entry) then State.Good := False; return; end if;
         for Item in Periodic_Item loop
            if Timing_Required (Item, Main, Has_Entry)
              and then Timing_Match (Item, Row, Main, Source, Unit_Name, Info, Workers)
            then
               State.Good := not State.Timing (Item) and then In_Order (Item, State.Timing);
               State.Timing (Item) := True;
               return;
            end if;
         end loop;
         State.Good := False;
      end if;
   end Check_Timing;

   --  Set-valued records need the exact arity and all three distinct
   --  names. Their serialization order need not match the call sites.
   subtype Triple_Start is Positive range 1 .. Word_Array'Last - 2;
   function Triple (F : Word_Array; Start : Triple_Start; A, B, C : String) return Boolean is
     ((for some J in Start .. Start + 2 => Matches (F (J), A))
      and then (for some J in Start .. Start + 2 => Matches (F (J), B))
      and then (for some J in Start .. Start + 2 => Matches (F (J), C)))
     with Global => null;

   --  The protected action's implicit object and the helper's scalar
   --  parameter are not external globals. A worker reads and writes
   --  the singleton. The three package variables are that singleton and
   --  the two tasks, irrespective of the number of private components.
   function Scalar_Globals
     (Row : Line; Owner : Scalar_Owner; Main, Computing : Boolean;
      Unit_Name, Object_Name, Entry_Name, First_Name, Second_Name : String) return Boolean
     with Global => null
   is
      F : Word_Array renames Row.Fields;
      Is_Task : constant Boolean := Owner in First_Task | Second_Task;
      Is_Package : constant Boolean := Owner = Unit_Root and then not Main;
      Base : constant Positive range 10 .. 11 :=
        (if Owner in Unit_Root | Take_Action or else Is_Task then 10 else 11);
      Calls : constant Positive range 22 .. 32 :=
        (if Is_Package then 32 elsif Is_Task then 26 else Base + 12);
      Flags : constant Positive range 28 .. 45 := (if Is_Package then 45 else Calls + 6);
   begin
      if Row.Count < 37 or else Row.Tail.Step /= Done or else Row.Tail.One /= Computing
        or else not Matches (F (4), "local") or else not Matches (F (5), "FALSE")
        or else not Matches (F (6),
          (case Owner is
             when Unit_Root => (if Main then "E_PROCEDURE" else "E_PACKAGE"),
             when Feed_Action | Publish_Action => "E_PROCEDURE",
             when Take_Action => "E_ENTRY",
             when Helper => "E_FUNCTION",
             when First_Task | Second_Task => "E_TASK_TYPE"))
      then return False; end if;
      if Owner /= Take_Action and then not Is_Task
        and then not Matches (F (7), (if Main or else Owner = Helper then "FALSE" else "TRUE"))
      then return False; end if;
      if not Matches (F (Base - (if Owner = Unit_Root then 2 else 3)), "ORIGIN_FLOW")
        or else (if Owner = Unit_Root then not Matches (F (9), "0")
                 else not Matches (F (Base - 2), "1") or else not Matches (F (Base - 1), Unit_Name))
        or else not Matches (F (Calls), "calls_proof") or else not Matches (F (Calls + 1), "0")
        or else not Matches (F (Calls + 2), "calls") or else not Matches (F (Calls + 3), "0")
        or else not Matches (F (Calls + 4), "calls_conditional") or else not Matches (F (Calls + 5), "0")
      then return False; end if;

      if Is_Task then
         return Row.Count = (if Computing then 38 else 37)
           and then Matches (F (10), "proper_proof_in") and then Matches (F (11), "0")
           and then Matches (F (12), "proper_input") and then Matches (F (13), "1")
           and then Matches (F (14), Object_Name)
           and then Matches (F (15), "proper_output") and then Matches (F (16), "1")
           and then Matches (F (17), Object_Name)
           and then Matches (F (18), "refined_proof_in") and then Matches (F (19), "0")
           and then Matches (F (20), "refined_input") and then Matches (F (21), "1")
           and then Matches (F (22), Object_Name)
           and then Matches (F (23), "refined_output") and then Matches (F (24), "1")
           and then Matches (F (25), Object_Name)
           and then Matches (F (32), "ENTRY_CALLS")
           and then (if Computing then Matches (Row.Tail.Target, Entry_Name));
      end if;
      return Row.Count = Flags + 11
        and then Matches (F (Base), "proper_proof_in")
        and then Matches (F (Base + 2), "proper_input")
        and then Matches (F (Base + 4), "proper_output")
        and then Matches (F (Base + 6), "refined_proof_in")
        and then Matches (F (Base + 8), "refined_input")
        and then Matches (F (Base + 10), "refined_output")
        and then (for all J in 0 .. 5 => Matches (F ((Base + 2 * J) + 1), "0"))
        and then (if Is_Package then
          Matches (F (22), "initializes") and then Matches (F (23), "3")
          and then Triple (F, 24, Object_Name, First_Name, Second_Name)
          and then Matches (F (27), "refined_initializes") and then Matches (F (28), "3")
          and then Triple (F, 29, Object_Name, First_Name, Second_Name)
          and then Matches (F (38), "local_packages") and then Matches (F (39), "0")
          and then Matches (F (40), "local_var") and then Matches (F (41), "3")
          and then Triple (F, 42, Object_Name, First_Name, Second_Name))
        and then Matches (F (Flags), (if Is_Package or else Owner = Helper then "TRUE" else "FALSE"))
        and then (for all J in 1 .. 3 => Matches (F (Flags + J), "FALSE"))
        and then Matches (F (Flags + 4), (if Is_Package then "FALSE" else "TRUE"))
        and then Matches (F (Flags + 5), "FALSE")
        and then Matches (F (Flags + 6), "ENTRY_CALLS");
   end Scalar_Globals;

   procedure Check_Scalar
     (State : in out Parser; Row : Line; Main : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology)
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
      G : Scalar_Graph renames State.Scalar;
      Object_Name : constant String := Unit_Name & "__" & Spelling (Source, Info.Protected_Object);
      Feed_Name : constant String := Object_Name & "T__" & Spelling (Source, Info.Routines (1).Spec_Name);
      Take_Name : constant String := Object_Name & "T__" & Spelling (Source, Info.Routines (2).Spec_Name);
      Publish_Name : constant String := Object_Name & "T__" & Spelling (Source, Info.Routines (3).Spec_Name);
      Helper_Name : constant String := Unit_Name & "__" & Spelling (Source, Info.Routines (4).Spec_Name);
      Entry_Name : constant String := Object_Name & "__" & Spelling (Source, Info.Routines (2).Spec_Name);
      First_Name : constant String := Unit_Name & "__" & Spelling (Source, Workers.Items (1).Declaration);
      Second_Name : constant String := Unit_Name & "__" & Spelling (Source, Workers.Items (2).Declaration);
      Owner : Scalar_Owner;
   begin
      if Matches (F (2), "EK_FLOW_SCOPE") then
         --  Visibility records include external scopes even in null Main.
         return;
      elsif Row.Count < 4 then
         State.Good := False;
         return;
      elsif Matches (F (2), "EK_PROTECTED_INSTANCE") then
         State.Good := not Main and then not G.Singleton and then Row.Count = 4
           and then Matches (F (3), Object_Name) and then Matches (F (4), "DEFAULT_PRIO");
         G.Singleton := True;
         return;
      elsif Matches (F (2), "EK_MAX_QUEUE_LENGTH") then
         State.Good := not Main and then not G.Queue and then Row.Count = 4
           and then Matches (F (3), Entry_Name) and then Matches (F (4), "0");
         G.Queue := True;
         return;
      elsif Matches (F (2), "EK_VOLATILES") then
         State.Good := not Main and then not G.Volatiles and then Row.Count = 12
           and then Matches (F (3), "AR") and then Matches (F (4), "1")
           and then Matches (F (5), Object_Name)
           and then Matches (F (6), "AW") and then Matches (F (7), "1")
           and then Matches (F (8), Object_Name)
           and then Matches (F (9), "ER") and then Matches (F (10), "0")
           and then Matches (F (11), "EW") and then Matches (F (12), "0");
         G.Volatiles := True;
         return;
      elsif Matches (F (2), "EK_SYNCHRONIZED") then
         State.Good := not Main and then not G.Synchronized_Objects and then Row.Count = 6
           and then Matches (F (3), "3") and then Triple (F, 4, Object_Name, First_Name, Second_Name);
         G.Synchronized_Objects := True;
         return;
      end if;

      if Matches (F (3), (if Main then "main" else Unit_Name)) then Owner := Unit_Root;
      elsif Main then State.Good := False; return;
      elsif Matches (F (3), Feed_Name) then Owner := Feed_Action;
      elsif Matches (F (3), Take_Name) then Owner := Take_Action;
      elsif Matches (F (3), Publish_Name) then Owner := Publish_Action;
      elsif Matches (F (3), Helper_Name) then Owner := Helper;
      elsif Matches (F (3), First_Name & "TK") then Owner := First_Task;
      elsif Matches (F (3), Second_Name & "TK") then Owner := Second_Task;
      else State.Good := False; return;
      end if;

      declare
         Selected : constant Scalar_Owner := Owner;
         Step     : Scalar_Step renames G.Progress (Selected);
         Is_Task : constant Boolean := Owner in First_Task | Second_Task;
         Computing : constant Boolean := Is_Task and then
           Workers.Items ((if Owner = First_Task then 1 else 2)).Target = 2;
      begin
         if Matches (F (2), "EK_TASK_INSTANCE") then
            State.Good := Is_Task and then Step = No_Rows and then Row.Count = 5
              and then Matches (F (4), (if Owner = First_Task then First_Name else Second_Name))
              and then Matches (F (5), "1");
            Step := Instanced;
         elsif Matches (F (2), "EK_DIRECT_CALLS") then
            State.Good := Step = (if Is_Task then Instanced else No_Rows)
              and then (if Computing then Row.Count = 7 and then Matches (F (4), "3")
                          and then Triple (F, 5, Take_Name, Helper_Name, Publish_Name)
                        elsif Is_Task then Row.Count = 5 and then Matches (F (4), "1")
                          and then Matches (F (5), Feed_Name)
                        else Row.Count = 4 and then Matches (F (4), "0"));
            Step := Called;
         elsif Matches (F (2), "EK_PROOF_DEPENDENCIES") then
            State.Good := Step = Called and then Row.Count = 4 and then Matches (F (4), "0");
            Step := Dependencies;
         elsif Matches (F (2), "EK_LOCKING_CALL") then
            --  GNAT keys this set by object prefix. The entry is the
            --  first acquisition in the computing worker, so a single
            --  row represents both acquisitions of this singleton.
            State.Good := Is_Task and then Step = Dependencies and then Row.Count = 5
              and then Matches (F (4), Object_Name)
              and then Matches (F (5), (if Computing then Take_Name else Feed_Name));
            Step := Locked;
         elsif Matches (F (2), "EK_GLOBALS") then
            State.Good := Step = (if Is_Task then Locked else Dependencies)
              and then Scalar_Globals (Row, Owner, Main, Computing, Unit_Name, Object_Name,
                                       Entry_Name, First_Name, Second_Name);
            Step := Analyzed;
         else
            State.Good := False;
         end if;
      end;
   end Check_Scalar;

   function Scalar_Covered (G : Scalar_Graph; Main : Boolean) return Boolean is
     (G.Singleton = (not Main) and then G.Queue = (not Main)
      and then G.Volatiles = (not Main) and then G.Synchronized_Objects = (not Main)
      and then (for all Owner in Scalar_Owner =>
        G.Progress (Owner) = (if not Main or else Owner = Unit_Root then Analyzed else No_Rows)))
     with Global => null;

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
      elsif Info.Protected_Routine_Count = 3 then
         Check_Scalar (State, Row, Main, Source, Unit_Name, Info, Workers);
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
         --  Check_Timing has already checked the periodic worker, the
         --  protected target and all five runtime callees on this row.
         if Periodic (Workers) and then Row.Count = 10 then
            State.Good := not Main and then not State.Calls (Producer (Workers));
            State.Calls (Producer (Workers)) := True;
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
     (if Info.Protected_Routine_Count = 3 then State.Part = Finished and then Scalar_Covered (State.Scalar, Main)
      else State.Part = Finished and then State.Root and then State.Singleton = (not Main)
      and then (not Periodic (Workers) or else
        (for all Item in Periodic_Item => State.Timing (Item) = Timing_Required (Item, Main, Has_Entry)))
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
               if Row.In_Word and then Row.Count >= 6 then Tail_Word (Row.Tail, Row.Fields (Row.Count)); end if;
               Row.In_Word := False;
            else
               Append (Row, C);
            end if;
         end if;
         if State.Good and then (EOF or else C = ASCII.LF) and then Row.Count > 0 then
            if Periodic (Workers) then
               Check_Timing (State, Row, Main, Has_Entry, Source, Unit_Name, Info, Workers);
            end if;
            if State.Good then
               case State.Part is
                  when Need_Body .. Need_Version => Header_Row (State, Row, Main, Stem, Unit_Name);
                  when Graph => Graph_Row (State, Row, Main, Has_Entry, Source, Unit_Name, Info, Workers);
                  when Finished => State.Good := False;
               end case;
            end if;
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
