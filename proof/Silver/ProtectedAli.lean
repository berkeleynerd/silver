module

public import Silver.ProtectedAliProjection

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali

/-! The source segment between Reaches_Singleton and the model reader.
The complete body comparison supplies the independent native input. These
fragments share the ALI tags and filenames, expanded name pieces, order
of owner and count checks, destinations of the four writes and the final
conjunction with the interpretation. Fixed code supplies the SPARK
declarations, loops, spelling and placement of those operations. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def OwnerCheck.render : OwnerCheck → Bytes
  | .belongs => driver_chars% "Is_Owner (State.Owner, Main, Info, Main_Functions, Main_Procedures)"
  | .fresh => driver_chars% "not State.Seen_Owners (State.Owner)"
  | .seen => driver_chars% "State.Seen_Owners (State.Owner)"
  | .unlocked => driver_chars% "not Evidence.Locks (State.Owner)"

def CountCheck.render : CountCheck → Bytes
  | .next => driver_chars% "State.Edges < State.Expected"
  | .exactCount => driver_chars% "State.Expected = State.Edges"

def VersionCheck.render : VersionCheck → Bytes
  | .fits => driver_chars% "not Item.Long"
  | .nonempty => driver_chars% " and then Item.Last >= Patch_First"
  | .family => driver_chars% "\n                    and then Item.Data (Version_Prefix'Range) = Version_Prefix"
  | .canonical => driver_chars% r###"
                    and then (Item.Last = Patch_First or else Item.Data (Patch_First) /= '0')"###
  | .digits => driver_chars% r###"
                    and then (for all I in Patch_First .. Item.Last => Item.Data (I) in '0' .. '9')"###

def Column.assignment : Column → Bytes
  | .calls => driver_chars% "Evidence.Calls (State.Owner) (T) := True;"
  | .locks => driver_chars% "Evidence.Locks (State.Owner) := True;"
  | .runtime => driver_chars% "Evidence.Runtime_Calls (State.Owner) (Op) := True;"
  | .localRuntime => driver_chars% "Evidence.Local_Runtime_Calls (State.Owner - Procedure_Base) (Op) := True;"

def FinalCheck.render : FinalCheck → Bytes
  | .good => driver_chars% "State.Good"
  | .eof => driver_chars% " and then EOF"
  | .finished => driver_chars% " and then State.Section = Finished"
  | .unitBody => driver_chars% " and then State.Unit_Body"
  | .specification => driver_chars% "\n        and then (Main or else State.Unit_Spec)"
  | .singleton => driver_chars% " and then State.Has_Instance = State.Has_Locking_Call"
  | .checksum => driver_chars% "\n        and then State.Spec_Dependency"
  | .coverage => driver_chars% r###"
        and then (for all I in Symbol => State.Seen_Owners (I) = Is_Owner (I, Main, Info, Main_Functions, Main_Procedures))"###

def literal (w : Bytes) : Bytes := ['"'] ++ w ++ ['"']

def resolutionSource : Bytes :=
  driver_chars% r###"   --  Each expanded Ada name draws its components from the 4096-byte source
   --  budget. The extra bytes cover GNAT's separators, synthetic T and suffix.
   --  The producer's full version word must fit this same buffer.
   Max_Word : constant Positive := Packages.Max_Source_Length + 16;
   Version_Prefix : constant String := "### ++ literal (Tag.word .family) ++
  driver_chars% r###";
   Patch_First : constant Positive := Version_Prefix'Last + 1;
   subtype Word_Length is Natural range 0 .. Max_Word;
   type Word is record
      Data : String (1 .. Max_Word) := (others => ' ');
      Last : Word_Length := 0;
      Long : Boolean := False;
   end record;

   procedure Reset (Item : in out Word) with Global => null is
   begin
      Item.Last := 0;
      Item.Long := False;
   end Reset;

   procedure Append (Item : in out Word; C : Character) with Global => null is
   begin
      if Item.Last = Max_Word then
         Item.Long := True;
      else
         Item.Last := Item.Last + 1;
         Item.Data (Item.Last) := C;
      end if;
   end Append;

   function Matches (Item : Word; Value : String) return Boolean is
     (not Item.Long and then Item.Data (1 .. Item.Last) = Value);

   function Spelling (Source : String; Name : Packages.Name_Span) return String
     with Post => Spelling'Result'First = 1
       and then Spelling'Result'Length <= Packages.Max_Source_Length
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

   function Bounded_Names (Unit_Name, Object_Name : String) return Boolean is
     (Unit_Name'First = 1 and then Unit_Name'Length <= Packages.Max_Source_Length
      and then Object_Name'First = 1 and then Object_Name'Length <= 2 * Packages.Max_Source_Length + 2);

   Package_Root : constant := Packages.Max_Routines + 1;
   Function_Base : constant := Package_Root;
   Procedure_Base : constant := Function_Base + Functions.Max_Functions;
   Runtime_Base : constant := Procedure_Base + Procedures.Max_Procedures;
   Unknown : constant := Runtime_Base + 2 + Names.Operation_Kind'Pos (Names.Operation_Kind'Last);
   subtype Symbol is Natural range 0 .. Unknown;
   subtype Runtime_Symbol is Symbol range Runtime_Base + 1 .. Unknown - 1;
   type Symbol_Set is array (Symbol) of Boolean with Pack;
   type Hash is array (1 .. 8) of Character;

   function Number (Item : Word; Limit : Natural; Value : out Natural) return Boolean
     with Side_Effects, Post => Value in 0 .. Limit;
   function Number (Item : Word; Limit : Natural; Value : out Natural) return Boolean is
   begin
      Value := 0;
      if Item.Long or else Item.Last = 0 or else (Item.Last > 1 and then Item.Data (1) = '0') then
         return False;
      end if;
      for I in 1 .. Item.Last loop
         pragma Loop_Invariant (Value <= Limit);
         if Item.Data (I) not in '0' .. '9' then
            return False;
         end if;
         declare
            D : constant Natural := Character'Pos (Item.Data (I)) - Character'Pos ('0');
         begin
            if D > Limit or else Value > (Limit - D) / 10 then
               return False;
            end if;
            Value := Value * 10 + D;
         end;
      end loop;
      return True;
   end Number;

   function Runtime_Id (Item : Word) return Symbol is
   begin
      for Op in Names.Operation_Kind loop
         if Matches (Item, (if Op in Names.Output_Call | Names.Partial_Output_Call
                            then "### ++ literal ioPrefix ++
  driver_chars% r###" else "### ++ literal argsPrefix ++
  driver_chars% r###") & Names.Operation_Name (Op))
         then
            return Runtime_Symbol'First + Names.Operation_Kind'Pos (Op);
         end if;
      end loop;
      return Unknown;
   end Runtime_Id;

   type Row_Kind is
     (Other, Unit_Row, Dependency, Version_Row, GG_Row, Direct, Locking,
      Instance, End_Marker);
   type Unit_Version is (Header, Graph, Finished);
   type Parser is record
      Good : Boolean := True;
      Section : Unit_Version := Header;
      Kind : Row_Kind := Other;
      Field : Natural range 0 .. Unknown + 8 := 0;
      Owner : Symbol := Unknown;
      Seen_Owners, Targets : Symbol_Set := (others => False);
      Expected, Edges : Natural range 0 .. Unknown := 0;
      Unit_Body, Unit_Spec, Spec_Dependency, Has_Instance, Has_Locking_Call : Boolean := False;
      Spec_Hash : Hash := (others => ' ');
      Release : Word;
      Selected_Dependency, Is_Spec : Boolean := False;
   end record;

   function Is_Owner
     (Name : Symbol; Main : Boolean; Info : Packages.Metadata;
      Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata) return Boolean is
     (if Main then Name = 0 or else Name in Function_Base + 1 .. Function_Base + Main_Functions.Count
       or else Name in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count
      else Name = Package_Root or else Name in 1 .. Info.Routine_Count);

   function Resolve
     (Item : Word; Source, Unit_Name, Object_Name : String; Info : Packages.Metadata;
      Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata) return Symbol
     with Pre => Bounded_Names (Unit_Name, Object_Name)
   is
   begin
      if Matches (Item, "### ++ literal mainName ++
  driver_chars% r###") then return 0; end if;
      if Matches (Item, Unit_Name) then return Package_Root; end if;
      for I in 1 .. Info.Routine_Count loop
         if Matches (Item, (if I <= Info.Protected_Routine_Count then Object_Name & "### ++ literal protectedSuffix ++
  driver_chars% r###" else Unit_Name & "### ++ literal separator ++
  driver_chars% r###") &
           Spelling (Source, Info.Routines (I).Spec_Name))
         then
            return I;
         end if;
      end loop;
      for I in 1 .. Main_Functions.Count loop
         if Matches (Item, "### ++ literal localPrefix ++
  driver_chars% r###" & Spelling (Source, (Main_Functions.Items (I).First, Main_Functions.Items (I).After))) then
            return Function_Base + I;
         end if;
      end loop;
      for I in 1 .. Main_Procedures.Count loop
         if Matches (Item, "### ++ literal localPrefix ++
  driver_chars% r###" & Spelling (Source, (Main_Procedures.Items (I).First, Main_Procedures.Items (I).After))) then
            return Procedure_Base + I;
         end if;
      end loop;
      return Runtime_Id (Item);
   end Resolve;

   function Source_Edge (Owner, Target : Symbol; Info : Packages.Metadata) return Boolean is
     (if Target not in 1 .. Info.Routine_Count then False
      elsif Owner = 0 then Info.Main_Direct_Callees (Target)
      elsif Owner in Info.Protected_Routine_Count + 1 .. Info.Routine_Count then
        Target < Owner and then Info.Routines (Owner).Direct_Callees (Target)
      else False);

   --  The local signature tables retain defining locations but no local
   --  call sets. Only Main or a later local can call a local. A function
   --  can call only functions, and the two tables have separate indices.
   function Local_Edge
     (Owner, Target : Symbol; Main_Functions : Functions.Metadata;
      Main_Procedures : Procedures.Metadata) return Boolean is
     (if Target in Function_Base + 1 .. Function_Base + Main_Functions.Count then
        Owner = 0
        or else (Owner in Function_Base + 1 .. Function_Base + Main_Functions.Count
                 and then Main_Functions.Items (Target - Function_Base).First <
                   Main_Functions.Items (Owner - Function_Base).First)
        or else (Owner in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count
                 and then Main_Functions.Items (Target - Function_Base).First <
                   Main_Procedures.Items (Owner - Procedure_Base).First)
      elsif Target in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count then
        Owner = 0
        or else (Owner in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count
                 and then Main_Procedures.Items (Target - Procedure_Base).First <
                   Main_Procedures.Items (Owner - Procedure_Base).First)
      else False)
     with Global => null;

"###

def consumeSource : Bytes :=
  driver_chars% r###"   procedure Consume_Word
     (State : in out Parser; Item : Word; Main : Boolean; Source, Stem, Unit_Name, Object_Name : String;
      Info : Packages.Metadata; Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata;
      Evidence : in out Receipt)
     with Pre => Stem'First = 1 and then Stem'Length <= Packages.Max_Source_Length
       and then Bounded_Names (Unit_Name, Object_Name)
   is
   begin
      if State.Field < Unknown + 8 then State.Field := State.Field + 1; end if;
      if State.Field = 1 then
         if State.Section = Finished then State.Good := False;
         elsif State.Section = Graph then
            State.Good := Matches (Item, "### ++ literal (Tag.word .graph) ++
  driver_chars% r###");
            State.Kind := GG_Row;
         elsif Matches (Item, "### ++ literal (Tag.word .unitRow) ++
  driver_chars% r###") then State.Kind := Unit_Row;
         elsif Matches (Item, "### ++ literal (Tag.word .dependency) ++
  driver_chars% r###") then State.Kind := Dependency;
         elsif Matches (Item, "### ++ literal (Tag.word .version) ++
  driver_chars% r###") then State.Kind := Version_Row;
         elsif Matches (Item, "### ++ literal (Tag.word .graph) ++
  driver_chars% r###") then State.Good := False;
         else State.Kind := Other;
         end if;
         return;
      end if;
      case State.Kind is
         when Unit_Row =>
            if State.Field = 2 then
               State.Is_Spec := not Main and then Matches (Item, Unit_Name & "### ++ literal (Tag.word .specMark) ++
  driver_chars% r###");
               State.Good := (State.Is_Spec and then not State.Unit_Spec)
                 or else (not State.Unit_Body and then Matches (Item, (if Main then "### ++ literal mainName ++
  driver_chars% r###" else Unit_Name) & "### ++ literal (Tag.word .bodyMark) ++
  driver_chars% r###"));
            elsif State.Field = 3 then
               State.Good := Matches (Item, (if Main then "### ++ literal (Tag.word .mainFile) ++
  driver_chars% r###" elsif State.Is_Spec then Stem & "### ++ literal (Tag.word .ads) ++
  driver_chars% r###" else Stem & "### ++ literal (Tag.word .adb) ++
  driver_chars% r###"));
               if State.Is_Spec then State.Unit_Spec := True; else State.Unit_Body := True; end if;
            end if;
         when Dependency =>
            if State.Field = 2 then State.Selected_Dependency := Matches (Item, Stem & "### ++ literal (Tag.word .ads) ++
  driver_chars% r###");
            elsif State.Selected_Dependency then
               if State.Field = 4 then
                  State.Good := not Item.Long and then Item.Last = 8
                    and then (for all I in 1 .. 8 => Item.Data (I) in '0' .. '9' | 'a' .. 'f' | 'A' .. 'F');
                  for I in 1 .. 8 loop State.Spec_Hash (I) := Item.Data (I); end loop;
               elsif State.Field = 5 then
                  State.Good := not State.Spec_Dependency and then Matches (Item, Unit_Name & "### ++ literal (Tag.word .specMark) ++
  driver_chars% r###");
                  State.Spec_Dependency := True;
               end if;
            end if;
         when Version_Row =>
            case State.Field is
               when 2 => State.Good := Matches (Item, "### ++ literal (Tag.word .spark) ++
  driver_chars% r###");
               when 3 => State.Good := Matches (Item, "### ++ literal (Tag.word .fsf) ++
  driver_chars% r###");
               when 4 =>
                  State.Good := "### ++ versionChecks.flatMap VersionCheck.render ++
  driver_chars% r###";
                  State.Release := Item;
               when others => State.Good := False;
            end case;
         when GG_Row =>
            if Matches (Item, "### ++ literal (Tag.word .direct) ++
  driver_chars% r###") then State.Kind := Direct;
            elsif Matches (Item, "### ++ literal (Tag.word .locking) ++
  driver_chars% r###") then State.Kind := Locking;
            elsif Matches (Item, "### ++ literal (Tag.word .singleton) ++
  driver_chars% r###") then State.Kind := Instance;
            elsif Matches (Item, "### ++ literal (Tag.word .finish) ++
  driver_chars% r###") then State.Kind := End_Marker;
            else State.Kind := Other;
            end if;
         when Direct | Locking =>
            if State.Field = 3 then
               State.Owner := Resolve (Item, Source, Unit_Name, Object_Name, Info, Main_Functions, Main_Procedures);
               State.Good := "### ++ OwnerCheck.render .belongs ++
  driver_chars% r###";
               if State.Kind = Direct then
                  State.Good := State.Good and then "### ++ OwnerCheck.render .fresh ++
  driver_chars% r###";
                  State.Seen_Owners (State.Owner) := True;
               else
                  State.Good := State.Good and then State.Owner <= Info.Routine_Count
                    and then "### ++ OwnerCheck.render .seen ++
  driver_chars% r###" and then "### ++ OwnerCheck.render .unlocked ++
  driver_chars% r###";
               end if;
            elsif State.Kind = Direct and then State.Field = 4 then
               declare
                  N : Natural;
               begin
                  State.Good := Number (Item, Unknown, N);
                  State.Expected := N;
                  --  Neither package elaboration nor any protected action
                  --  contains a call, including in an unused operation.
                  if State.Owner = Package_Root or else State.Owner in 1 .. Info.Protected_Routine_Count then
                     State.Good := State.Good and then N = 0;
                  end if;
               end;
            elsif State.Kind = Locking and then State.Field = 4 then
               State.Good := Matches (Item, Object_Name);
            else
               declare
                  T : constant Symbol := Resolve (Item, Source, Unit_Name, Object_Name, Info, Main_Functions, Main_Procedures);
               begin
                  if State.Kind = Locking then
                     State.Good := State.Field = 5 and then State.Owner <= Info.Routine_Count
                       and then T in 1 .. Info.Protected_Routine_Count and then Source_Edge (State.Owner, T, Info);
                     if State.Good then
                        "### ++ Column.assignment .locks ++
  driver_chars% r###"
                        State.Has_Locking_Call := True;
                     end if;
                  else
                     State.Good := "### ++ CountCheck.render .next ++
  driver_chars% r###" and then not State.Targets (T) and then T /= Unknown;
                     if State.Good then
                        State.Targets (T) := True;
                        State.Edges := State.Edges + 1;
                        if T in 1 .. Info.Routine_Count then
                           State.Good := Source_Edge (State.Owner, T, Info);
                           if State.Good and then State.Owner <= Info.Routine_Count then
                              "### ++ Column.assignment .calls ++
  driver_chars% r###"
                           end if;
                        elsif T in Runtime_Symbol then
                           declare
                              Op : constant Names.Operation_Kind := Names.Operation_Kind'Val (T - Runtime_Symbol'First);
                           begin
                              if State.Owner in Owner_Id then
                                 "### ++ Column.assignment .runtime ++
  driver_chars% r###"
                              elsif State.Owner in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count then
                                 "### ++ Column.assignment .localRuntime ++
  driver_chars% r###"
                              else
                                 State.Good := False;
                              end if;
                           end;
                        else
                           State.Good := Main and then Local_Edge (State.Owner, T, Main_Functions, Main_Procedures);
                        end if;
                     end if;
                  end if;
               end;
            end if;
         when Instance =>
            if State.Field = 3 then State.Good := not State.Has_Instance and then Matches (Item, Object_Name);
            elsif State.Field = 4 then State.Good := Matches (Item, "### ++ literal (Tag.word .defaultPriority) ++
  driver_chars% r###"); State.Has_Instance := True;
            else State.Good := False;
            end if;
         when End_Marker => State.Good := False;
         when Other => null;
      end case;
   end Consume_Word;

"###

def finishSource : Bytes :=
  driver_chars% r###"   procedure End_Line (State : in out Parser) with Global => null is
   begin
      if State.Field = 0 then return; end if;
      State.Good := State.Good and then (case State.Kind is
         when Unit_Row => State.Field >= 4,
         when Dependency => not State.Selected_Dependency or else State.Field = 5,
         when Version_Row => State.Field = 4,
         when GG_Row => False,
         when Direct => State.Field >= 4 and then "### ++ CountCheck.render .exactCount ++
  driver_chars% r###",
         when Locking => State.Field = 5,
         when Instance => State.Field = 4,
         when End_Marker => State.Field = 2,
         when Other => True);
      if State.Kind = Version_Row then State.Section := Graph;
      elsif State.Kind = End_Marker then State.Section := Finished;
      end if;
      State.Field := 0;
      State.Kind := Other;
      State.Expected := 0;
      State.Edges := 0;
      State.Targets := (others => False);
      State.Selected_Dependency := False;
   end End_Line;

"###

def readSource : Bytes :=
  driver_chars% r###"   procedure Read_Unit
     (Final, Phase_One : String; Main : Boolean; Source, Stem, Unit_Name, Object_Name : String;
      Info : Packages.Metadata; Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata;
      Evidence : in out Receipt; Spec_Checksum : out Hash; Release : out Word; Good : out Boolean)
     with Pre => Silver_Platform.Valid_Path (Final) and then Silver_Platform.Valid_Path (Phase_One)
       and then Stem'First = 1 and then Stem'Length <= Packages.Max_Source_Length
       and then Bounded_Names (Unit_Name, Object_Name)
   is
      use Silver_Libc;
      Left, Right : System.Address;
      State : Parser;
      Item : Word;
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
         elsif A > 127 or else A = 0 then
            State.Good := False;
         else
            C := Character'Val (A);
            if C not in ' ' | ASCII.HT | ASCII.CR | ASCII.LF then Append (Item, C); end if;
         end if;
         if State.Good and then (EOF or else C in ' ' | ASCII.HT | ASCII.CR | ASCII.LF) then
            if Item.Last /= 0 then
               Consume_Word (State, Item, Main, Source, Stem, Unit_Name, Object_Name, Info,
                             Main_Functions, Main_Procedures, Evidence);
               Reset (Item);
            end if;
            if State.Good and then (EOF or else C = ASCII.LF) then End_Line (State); end if;
         end if;
      end loop;
      if Left /= System.Null_Address then A := C_Close (Left); State.Good := State.Good and then A = 0; end if;
      if Right /= System.Null_Address then B := C_Close (Right); State.Good := State.Good and then B = 0; end if;
      Spec_Checksum := State.Spec_Hash;
      Release := State.Release;
      --  Phase one serializes the union of this unit's registered locking
      --  calls. Declaring a singleton with only call-free operations
      --  contributes no instance row to its package ALI.
      Good := "### ++ checks.flatMap FinalCheck.render ++
  driver_chars% r###";
   end Read_Unit;

"###

def source : Bytes := resolutionSource ++ consumeSource ++ finishSource ++ readSource

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
