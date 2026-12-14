with Interfaces.C;
with System;
with Silver_Image_Model;
with Silver_Libc;
with Silver_Platform;

package body Silver_Protected_Report_Evidence with SPARK_Mode => On is
   use type Interfaces.C.int;
   use type System.Address;
   use type Packages.Name_Span;
   use type Metadata.Ceiling_Assessment;
   use type Silver_Image_Model.Plan_Kind;

   function Reaches_Singleton (Info : Packages.Metadata; Evidence : Receipt) return Boolean is
      May_Lock : Routine_Set := (others => False);
   begin
      --  The source resolver numbers ordinary callees before their callers.
      for R in 1 .. Info.Routine_Count loop
         May_Lock (R) := Evidence.Locks (R) or else
           (for some I in 1 .. R - 1 => Evidence.Calls (R) (I) and then May_Lock (I));
         pragma Loop_Invariant (Static => (for all I in 1 .. R => May_Lock (I) = From_Routine (Evidence, I)));
      end loop;
      return Evidence.Locks (0) or else
        (for some I in 1 .. Info.Routine_Count => Evidence.Calls (0) (I) and then May_Lock (I));
   end Reaches_Singleton;

   --  Each expanded Ada name draws its components from the 4096-byte source
   --  budget. The extra bytes cover GNAT's separators, synthetic T and suffix.
   --  The producer's full version word must fit this same buffer.
   Max_Word : constant Positive := Packages.Max_Source_Length + 16;
   Version_Prefix : constant String := "16.1.";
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
                            then "silver_io__" else "silver_arguments__") & Names.Operation_Name (Op))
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
      if Matches (Item, "main") then return 0; end if;
      if Matches (Item, Unit_Name) then return Package_Root; end if;
      for I in 1 .. Info.Routine_Count loop
         if Matches (Item, (if I <= Info.Protected_Routine_Count then Object_Name & "T__" else Unit_Name & "__") &
           Spelling (Source, Info.Routines (I).Spec_Name))
         then
            return I;
         end if;
      end loop;
      for I in 1 .. Main_Functions.Count loop
         if Matches (Item, "main__" & Spelling (Source, (Main_Functions.Items (I).First, Main_Functions.Items (I).After))) then
            return Function_Base + I;
         end if;
      end loop;
      for I in 1 .. Main_Procedures.Count loop
         if Matches (Item, "main__" & Spelling (Source, (Main_Procedures.Items (I).First, Main_Procedures.Items (I).After))) then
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

   procedure Consume_Word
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
            State.Good := Matches (Item, "GG");
            State.Kind := GG_Row;
         elsif Matches (Item, "U") then State.Kind := Unit_Row;
         elsif Matches (Item, "D") then State.Kind := Dependency;
         elsif Matches (Item, "QQ") then State.Kind := Version_Row;
         elsif Matches (Item, "GG") then State.Good := False;
         else State.Kind := Other;
         end if;
         return;
      end if;
      case State.Kind is
         when Unit_Row =>
            if State.Field = 2 then
               State.Is_Spec := not Main and then Matches (Item, Unit_Name & "%s");
               State.Good := (State.Is_Spec and then not State.Unit_Spec)
                 or else (not State.Unit_Body and then Matches (Item, (if Main then "main" else Unit_Name) & "%b"));
            elsif State.Field = 3 then
               State.Good := Matches (Item, (if Main then "main.adb" elsif State.Is_Spec then Stem & ".ads" else Stem & ".adb"));
               if State.Is_Spec then State.Unit_Spec := True; else State.Unit_Body := True; end if;
            end if;
         when Dependency =>
            if State.Field = 2 then State.Selected_Dependency := Matches (Item, Stem & ".ads");
            elsif State.Selected_Dependency then
               if State.Field = 4 then
                  State.Good := not Item.Long and then Item.Last = 8
                    and then (for all I in 1 .. 8 => Item.Data (I) in '0' .. '9' | 'a' .. 'f' | 'A' .. 'F');
                  for I in 1 .. 8 loop State.Spec_Hash (I) := Item.Data (I); end loop;
               elsif State.Field = 5 then
                  State.Good := not State.Spec_Dependency and then Matches (Item, Unit_Name & "%s");
                  State.Spec_Dependency := True;
               end if;
            end if;
         when Version_Row =>
            case State.Field is
               when 2 => State.Good := Matches (Item, "SPARKVERSION");
               when 3 => State.Good := Matches (Item, "FSF");
               when 4 =>
                  State.Good := not Item.Long and then Item.Last >= Patch_First
                    and then Item.Data (Version_Prefix'Range) = Version_Prefix
                    and then (Item.Last = Patch_First or else Item.Data (Patch_First) /= '0')
                    and then (for all I in Patch_First .. Item.Last => Item.Data (I) in '0' .. '9');
                  State.Release := Item;
               when others => State.Good := False;
            end case;
         when GG_Row =>
            if Matches (Item, "EK_DIRECT_CALLS") then State.Kind := Direct;
            elsif Matches (Item, "EK_LOCKING_CALL") then State.Kind := Locking;
            elsif Matches (Item, "EK_PROTECTED_INSTANCE") then State.Kind := Instance;
            elsif Matches (Item, "EK_END_MARKER") then State.Kind := End_Marker;
            else State.Kind := Other;
            end if;
         when Direct | Locking =>
            if State.Field = 3 then
               State.Owner := Resolve (Item, Source, Unit_Name, Object_Name, Info, Main_Functions, Main_Procedures);
               State.Good := Is_Owner (State.Owner, Main, Info, Main_Functions, Main_Procedures);
               if State.Kind = Direct then
                  State.Good := State.Good and then not State.Seen_Owners (State.Owner);
                  State.Seen_Owners (State.Owner) := True;
               else
                  State.Good := State.Good and then State.Owner <= Info.Routine_Count
                    and then State.Seen_Owners (State.Owner) and then not Evidence.Locks (State.Owner);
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
                        Evidence.Locks (State.Owner) := True;
                        State.Has_Locking_Call := True;
                     end if;
                  else
                     State.Good := State.Edges < State.Expected and then not State.Targets (T) and then T /= Unknown;
                     if State.Good then
                        State.Targets (T) := True;
                        State.Edges := State.Edges + 1;
                        if T in 1 .. Info.Routine_Count then
                           State.Good := Source_Edge (State.Owner, T, Info);
                           if State.Good and then State.Owner <= Info.Routine_Count then
                              Evidence.Calls (State.Owner) (T) := True;
                           end if;
                        elsif T in Runtime_Symbol then
                           declare
                              Op : constant Names.Operation_Kind := Names.Operation_Kind'Val (T - Runtime_Symbol'First);
                           begin
                              if State.Owner in Owner_Id then
                                 Evidence.Runtime_Calls (State.Owner) (Op) := True;
                              elsif State.Owner in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count then
                                 Evidence.Local_Runtime_Calls (State.Owner - Procedure_Base) (Op) := True;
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
            elsif State.Field = 4 then State.Good := Matches (Item, "DEFAULT_PRIO"); State.Has_Instance := True;
            else State.Good := False;
            end if;
         when End_Marker => State.Good := False;
         when Other => null;
      end case;
   end Consume_Word;

   procedure End_Line (State : in out Parser) with Global => null is
   begin
      if State.Field = 0 then return; end if;
      State.Good := State.Good and then (case State.Kind is
         when Unit_Row => State.Field >= 4,
         when Dependency => not State.Selected_Dependency or else State.Field = 5,
         when Version_Row => State.Field = 4,
         when GG_Row => False,
         when Direct => State.Field >= 4 and then State.Expected = State.Edges,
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

   procedure Read_Unit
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
      Absolute_Dependency : Boolean := False;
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
         elsif A = 0 or else A > 255 or else (A > 127 and then not Absolute_Dependency) then
            State.Good := False;
         else
            C := Character'Val (A);
            --  GNAT records the absolute configuration path on a D row.
            --  Its bytes, including spaces, cannot name the selected spec.
            if State.Kind = Dependency and then State.Field = 1 and then C = '/'
              and then (Item.Last = 0 or else (Item.Last = 1 and then Item.Data (1) = '"'))
            then
               Absolute_Dependency := True;
            end if;
            if C not in ' ' | ASCII.HT | ASCII.CR | ASCII.LF then Append (Item, C); end if;
         end if;
         if State.Good and then (EOF or else C in ' ' | ASCII.HT | ASCII.CR | ASCII.LF) then
            if Item.Last /= 0 then
               Consume_Word (State, Item, Main, Source, Stem, Unit_Name, Object_Name, Info,
                             Main_Functions, Main_Procedures, Evidence);
               Reset (Item);
            end if;
            if State.Good and then (EOF or else C = ASCII.LF) then
               End_Line (State);
               Absolute_Dependency := False;
            end if;
         end if;
      end loop;
      if Left /= System.Null_Address then A := C_Close (Left); State.Good := State.Good and then A = 0; end if;
      if Right /= System.Null_Address then B := C_Close (Right); State.Good := State.Good and then B = 0; end if;
      Spec_Checksum := State.Spec_Hash;
      Release := State.Release;
      --  Phase one serializes the union of this unit's registered locking
      --  calls. Declaring a singleton with only call-free operations
      --  contributes no instance row to its package ALI.
      Good := State.Good and then EOF and then State.Section = Finished and then State.Unit_Body
        and then (Main or else State.Unit_Spec) and then State.Has_Instance = State.Has_Locking_Call
        and then State.Spec_Dependency
        and then (for all I in Symbol => State.Seen_Owners (I) = Is_Owner (I, Main, Info, Main_Functions, Main_Procedures));
   end Read_Unit;

   --  GNAT's typed Why input encodes this path to a verification-condition label
   --  as arrays. Tokens inside a quoted Silver literal cannot act as brackets,
   --  commas or AST tags. Node numbers and the check number vary between runs.
   type Mark is (Left_Array, Right_Array, Left_Object, Right_Object, Comma, Node_Number, Assert_Tag, Location_Tag,
                 Main_File, Line_Number, Label_Tag, Annotation, Other);
   type Marks is array (Positive range <>) of Mark;
   Pattern : constant Marks :=
     (Left_Array, Assert_Tag, Comma, Node_Number, Comma, Node_Number, Comma,
      Left_Array, Location_Tag, Comma, Node_Number, Comma, Node_Number, Comma,
      Left_Array, Main_File, Comma, Line_Number, Right_Array, Comma,
      Left_Array, Label_Tag, Comma, Node_Number, Comma, Node_Number, Comma, Left_Array);
   subtype Field_Number is Natural range 0 .. 10;
   type Model_Scan is record
      Depth : Silver_Image_Model.Byte_Count := 0;
      Theory_Field, Function_Field, Identifier_Field, Name_Field : Field_Number := 0;
      Theory_Tag, Main_Theory, Function_Tag, Identifier_Tag, Name_Tag, Def : Boolean := False;
      Theory_Goals : Natural range 0 .. 2 := 0;
      Theory_Invalid : Boolean := False;
      Matched : Natural range 0 .. Pattern'Last - 1 := 0;
      Loc_Line : Natural := 0;
      Main_Location : Boolean := False;
      Labels_Depth : Silver_Image_Model.Byte_Count := 0;
      Label_Goals : Natural range 0 .. 2 := 0;
      Has_Annotation, Invalid_Goal : Boolean := False;
      Found, Failed : Boolean := False;
      Quoted, Escaped, Digits_Pending : Boolean := False;
      Token : Word;
   end record;

   function Decimal (Text : String; Value : out Natural) return Boolean
     with Side_Effects;
   function Decimal (Text : String; Value : out Natural) return Boolean is
   begin
      Value := 0;
      if Text'Length = 0 then return False; end if;
      for C of Text loop
         if C not in '0' .. '9' then return False; end if;
         declare D : constant Natural := Character'Pos (C) - Character'Pos ('0');
         begin
            if Value > (Natural'Last - D) / 10 then return False; end if;
            Value := Value * 10 + D;
         end;
      end loop;
      return True;
   end Decimal;

   function Ceiling_Goal
     (Item : Word; Source : String; Info : Packages.Metadata; Label_Line : Natural;
      Registered : out Boolean) return Boolean
     with Side_Effects;
   function Ceiling_Goal
     (Item : Word; Source : String; Info : Packages.Metadata; Label_Line : Natural;
      Registered : out Boolean) return Boolean
   is
      Prefix : constant String := "GP_Check:";
      Kind : constant String := ":VC_CEILING_PRIORITY_PROTOCOL:";
      File : constant String := "main.adb:";
      P, Start : Positive range 1 .. Max_Word + 1;
      Line, Column : Natural;
      OK : Boolean;
   begin
      Registered := False;
      if Item.Last <= Prefix'Length or else Item.Data (1 .. Prefix'Length) /= Prefix then
         return False;
      end if;
      Start := Prefix'Length + 1;
      P := Start;
      while P <= Item.Last and then Item.Data (P) in '0' .. '9' loop P := P + 1; end loop;
      if P = Start or else P + Kind'Length - 1 > Item.Last
        or else Item.Data (P .. P + Kind'Length - 1) /= Kind then return False; end if;
      Registered := True;
      P := P + Kind'Length;
      if Item.Long or else P + File'Length > Item.Last
        or else Item.Data (P .. P + File'Length - 1) /= File then return False; end if;
      P := P + File'Length;
      Start := P;
      while P <= Item.Last and then Item.Data (P) in '0' .. '9' loop P := P + 1; end loop;
      OK := Decimal (Item.Data (Start .. P - 1), Line);
      if not OK or else P >= Item.Last or else Item.Data (P) /= ':' or else Line /= Label_Line then
         return False;
      end if;
      OK := Decimal (Item.Data (P + 1 .. Item.Last), Column);
      return OK and then Info.Main_Name.First /= 0 and then Metadata.Position_At
        (Source, Info.Units (Metadata.Units.Main_Body), Line, Column) = Info.Main_Name.First;
   end Ceiling_Goal;

   procedure Scope_Event (Scan : in out Model_Scan; M : Mark)
     with Global => null,
       Post => (Static => Scan.Quoted = Scan.Quoted'Old
         and then Scan.Escaped = Scan.Escaped'Old
         and then Scan.Digits_Pending = Scan.Digits_Pending'Old
         and then Scan.Token = Scan.Token'Old)
   is
      use type Silver_Image_Model.Byte_Count;
      procedure Advance (N : in out Field_Number) with Global => null is
      begin
         if N < Field_Number'Last then N := N + 1; end if;
      end Advance;
   begin
      if M in Left_Array | Left_Object then
         if Scan.Depth = Silver_Image_Model.Byte_Count'Last then Scan.Failed := True; return; end if;
         Scan.Depth := Scan.Depth + 1;
         case Scan.Depth is
            when 3 =>
               Scan.Theory_Field := 0; Scan.Theory_Tag := False; Scan.Main_Theory := False;
               Scan.Theory_Goals := 0; Scan.Theory_Invalid := False;
            when 5 =>
               Scan.Function_Field := 0; Scan.Function_Tag := False; Scan.Identifier_Tag := False;
               Scan.Name_Tag := False; Scan.Def := False;
            when 6 => Scan.Identifier_Field := 0;
            when 7 => Scan.Name_Field := 0;
            when others => null;
         end case;
      elsif M in Right_Array | Right_Object then
         if Scan.Depth = 0 then Scan.Failed := True; return; end if;
         if Scan.Depth = 3 and then Scan.Theory_Tag and then Scan.Main_Theory then
            Scan.Failed := Scan.Failed or else Scan.Theory_Invalid;
            if Scan.Theory_Goals /= 0 then
               Scan.Failed := Scan.Failed or else Scan.Found or else Scan.Theory_Goals > 1;
               Scan.Found := True;
            end if;
         end if;
         Scan.Depth := Scan.Depth - 1;
      elsif M = Comma then
         case Scan.Depth is
            when 3 => Advance (Scan.Theory_Field);
            when 5 => Advance (Scan.Function_Field);
            when 6 => Advance (Scan.Identifier_Field);
            when 7 => Advance (Scan.Name_Field);
            when others => null;
         end case;
      elsif Scan.Quoted then
         case Scan.Depth is
            when 3 =>
               if Scan.Theory_Field = 0 then Scan.Theory_Tag := Matches (Scan.Token, "W_THEORY_DECLARATION");
               elsif Scan.Theory_Field = 4 then
                  Scan.Main_Theory := not Scan.Token.Long and then
                    Metadata.Folded (Scan.Token.Data (1 .. Scan.Token.Last)) = "main__subprogram_def";
               end if;
            when 5 =>
               if Scan.Theory_Field = 3 and then Scan.Function_Field = 0 then
                  Scan.Function_Tag := Matches (Scan.Token, "W_FUNCTION_DECL");
               end if;
            when 6 =>
               if Scan.Function_Field = 3 and then Scan.Identifier_Field = 0 then
                  Scan.Identifier_Tag := Matches (Scan.Token, "W_IDENTIFIER");
               end if;
            when 7 =>
               if Scan.Function_Field = 3 and then Scan.Identifier_Field = 3 then
                  if Scan.Name_Field = 0 then Scan.Name_Tag := Matches (Scan.Token, "W_NAME");
                  elsif Scan.Name_Field = 3 then Scan.Def := Matches (Scan.Token, "def");
                  end if;
               end if;
            when others => null;
         end case;
      end if;
   end Scope_Event;

   --  An event observes the completed lexer token. Only the byte reader
   --  changes the token and the quoted, escaped or digit-pending lexer state.
   procedure Event
     (Scan : in out Model_Scan; M : Mark; Source : String; Info : Packages.Metadata)
     with Global => null,
       Post => (Static => Scan.Quoted = Scan.Quoted'Old
         and then Scan.Escaped = Scan.Escaped'Old
         and then Scan.Digits_Pending = Scan.Digits_Pending'Old
         and then Scan.Token = Scan.Token'Old)
   is
      use type Silver_Image_Model.Byte_Count;
      Expected : constant Mark := Pattern (Scan.Matched + 1);
      Fits : Boolean := M = Expected;
   begin
      Scope_Event (Scan, M);
      if Scan.Labels_Depth /= 0 then
         --  Why labels are a set. GNAT may emit the GP_Check name before
         --  or after vc:annotation. Count only members of this label list.
         if M = Right_Array and then Scan.Depth < Scan.Labels_Depth then
            if Scan.Has_Annotation then
               Scan.Theory_Invalid := Scan.Theory_Invalid or else Scan.Invalid_Goal;
               Scan.Theory_Goals := Natural'Min (2, Scan.Theory_Goals + Scan.Label_Goals);
            end if;
            Scan.Labels_Depth := 0;
         elsif Scan.Depth = Scan.Labels_Depth and then Scan.Quoted then
            if M = Annotation then
               Scan.Has_Annotation := True;
            else
               declare
                  Registered, Located : Boolean;
               begin
                  Located := Ceiling_Goal (Scan.Token, Source, Info, Scan.Loc_Line, Registered);
                  if Registered then
                     Scan.Invalid_Goal := Scan.Invalid_Goal or else not (Scan.Main_Location and Located);
                     Scan.Label_Goals := Natural'Min (2, Scan.Label_Goals + 1);
                  end if;
               end;
            end if;
         end if;
         return;
      elsif Expected = Main_File and then Scan.Quoted then
         Scan.Main_Location := M = Main_File;
         Fits := True;
      elsif Expected = Line_Number and then M = Node_Number then
         declare
            Valid_Line : Boolean;
         begin
            Valid_Line := Number (Scan.Token, Packages.Max_Source_Length + 1, Scan.Loc_Line);
            Scan.Main_Location := Scan.Main_Location and then Valid_Line;
            Fits := True;
         end;
      end if;
      if Fits then
         if Scan.Matched = Pattern'Last - 1 then
            if Scan.Theory_Tag and then Scan.Theory_Field = 3 and then Scan.Function_Tag
              and then Scan.Function_Field = 9 and then Scan.Identifier_Tag and then Scan.Name_Tag and then Scan.Def
            then
               Scan.Labels_Depth := Scan.Depth;
               Scan.Label_Goals := 0;
               Scan.Has_Annotation := False;
               Scan.Invalid_Goal := False;
            end if;
            Scan.Matched := 0;
         else
            Scan.Matched := Scan.Matched + 1;
         end if;
      elsif M = Left_Array then
         Scan.Matched := 1;
      else
         Scan.Matched := 0;
      end if;
   end Event;

   procedure Model_Byte (Scan : in out Model_Scan; C : Character; Source : String; Info : Packages.Metadata)
     with Global => null,
       Post => (Static =>
         Scan.Quoted = (if Scan.Quoted'Old then Scan.Escaped'Old or else C /= '"' else C = '"')
         and then Scan.Escaped =
           (if Scan.Quoted'Old then not Scan.Escaped'Old and then C = '\' else Scan.Escaped'Old)
         and then Scan.Digits_Pending =
           (if Scan.Quoted'Old then Scan.Digits_Pending'Old else C in '0' .. '9'))
   is
   begin
      if Scan.Quoted then
         if Scan.Escaped then Scan.Escaped := False;
         elsif C = '\' then Scan.Escaped := True; Scan.Token.Long := True;
         elsif C = '"' then
            declare Tag : constant Mark :=
                (if Matches (Scan.Token, "W_ASSERT") then Assert_Tag
                 elsif Matches (Scan.Token, "W_LOC_LABEL") then Location_Tag
                 elsif Matches (Scan.Token, "main.adb") then Main_File
                 elsif Matches (Scan.Token, "W_LABEL") then Label_Tag
                 elsif Matches (Scan.Token, "vc:annotation") then Annotation
                 else Other);
            begin Event (Scan, Tag, Source, Info); end;
            Scan.Quoted := False;
         else Append (Scan.Token, C);
         end if;
         return;
      end if;
      if C in '0' .. '9' then
         if not Scan.Digits_Pending then Reset (Scan.Token); Scan.Digits_Pending := True; end if;
         Append (Scan.Token, C);
         return;
      elsif Scan.Digits_Pending then
         Event (Scan, Node_Number, Source, Info);
         Scan.Digits_Pending := False;
      end if;
      case C is
         when '"' => Reset (Scan.Token); Scan.Quoted := True;
         when '{' => Event (Scan, Left_Object, Source, Info);
         when '}' => Event (Scan, Right_Object, Source, Info);
         when '[' => Event (Scan, Left_Array, Source, Info);
         when ']' => Event (Scan, Right_Array, Source, Info);
         when ',' => Event (Scan, Comma, Source, Info);
         when ' ' | ASCII.LF | ASCII.CR | ASCII.HT => null;
         when others => Event (Scan, Other, Source, Info);
      end case;
   end Model_Byte;

   function Shell_Argument (Name : String) return String
     with Pre => Silver_Platform.Valid_Path (Name),
       Post => Shell_Argument'Result'First = 1
         and then Shell_Argument'Result'Length <= 2 * Name'Length + 2;
   function Shell_Argument (Name : String) return String is
      Text : String (1 .. 2 * Name'Length + 2) := (others => ' ');
      N : Positive := 1;
   begin
      Text (1) := '"';
      for I in Name'Range loop
         pragma Loop_Invariant (N <= 1 + 2 * (I - Name'First));
         if Name (I) in '"' | '\' | '$' | Character'Val (96) then
            N := N + 1;
            Text (N) := '\';
         end if;
         N := N + 1;
         Text (N) := Name (I);
      end loop;
      Text (N + 1) := '"';
      return Text (1 .. N + 1);
   end Shell_Argument;

   procedure Read_Model
     (Path, Source : String; Info : Packages.Metadata; Evidence : in out Receipt)
     with Pre => Silver_Platform.Valid_Path (Path);
   procedure Read_Model
     (Path, Source : String; Info : Packages.Metadata; Evidence : in out Receipt)
   is
      use Silver_Libc;
      File : System.Address;
      Current : Silver_Image_Model.State := Silver_Image_Model.Initial_State;
      Scan : Model_Scan;
      C, Error : Interfaces.C.int;
   begin
      File := C_Open (Interfaces.C.To_C (Path), Interfaces.C.To_C ("rb"));
      if File = System.Null_Address then
         --  A genuine zero-VC Main may have no work order. Discriminate that
         --  case from an unreadable file or dangling link in the same private
         --  directory from which both complete Main ALIs have just been read.
         C := C_System (Interfaces.C.To_C ("set -- " & Shell_Argument (Path) &
           "; test ! -e ""$1"" && test ! -L ""$1"""));
         Evidence.Model_Checked := C = 0;
         Evidence.Model_Ceiling := False;
         return;
      end if;
      loop
         C := C_Get (File);
         exit when C < 0 or else C > 255 or else Scan.Failed;
         Silver_Image_Model.Consume (Current, Character'Val (C));
         Model_Byte (Scan, Character'Val (C), Source, Info);
      end loop;
      Error := C_Error (File);
      Evidence.Model_Checked := C < 0 and then Error = 0 and then not Scan.Failed and then not Scan.Quoted
        and then Silver_Image_Model.Finish (Current).Kind /= Silver_Image_Model.Invalid_Model;
      C := C_Close (File);
      Evidence.Model_Checked := Evidence.Model_Checked and then C = 0;
      Evidence.Model_Ceiling := Scan.Found;
   end Read_Model;

   procedure Assess
     (Report_Directory, Package_Stem, Source : String; Info : Packages.Metadata;
      Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata;
      Main_Own_Direct_Uses : Names.Operation_Set;
      Result : out Metadata.Ceiling_Assessment)
   is
      Evidence : Receipt;
   begin
      if Info.Protected_Object /= Packages.No_Name and then Packages.Complete_Metadata (Source, Info)
        and then Packages.Has_Main_Declaration (Source, Info)
        and then Silver_Platform.Valid_Path (Report_Directory)
        and then Package_Stem'Length in 1 .. Packages.Max_Source_Length
      then
         declare
            Directory : constant String (1 .. Report_Directory'Length) := Report_Directory;
            Stem : constant String (1 .. Package_Stem'Length) := Package_Stem;
            P : constant String := Spelling (Source, (Info.Name_First, Info.Name_After));
            Obj : constant String := P & "__" & Spelling (Source, Info.Protected_Object);
            Main : constant String := Directory & "/main~1.ali";
            Main_Phase_One : constant String := Directory & "/phase1/main~1.ali";
            Unit_File : constant String := Directory & "/" & Stem & "~1.ali";
            Unit_Phase_One : constant String := Directory & "/phase1/" & Stem & "~1.ali";
            Model : constant String := Directory & "/main.gnat-json";
            Main_Checksum, Unit_Checksum : Hash;
            Main_Release, Unit_Release : Word;
            Good : Boolean;
         begin
            if Metadata.Package_File (Source, Metadata.For_Main (Info)) = Stem & ".ads"
              and then Silver_Platform.Valid_Path (Main) and then Silver_Platform.Valid_Path (Main_Phase_One)
              and then Silver_Platform.Valid_Path (Unit_File) and then Silver_Platform.Valid_Path (Unit_Phase_One)
              and then Silver_Platform.Valid_Path (Model)
            then
               Read_Unit (Main, Main_Phase_One, True, Source, Stem, P, Obj, Info,
                          Main_Functions, Main_Procedures, Evidence, Main_Checksum, Main_Release, Good);
               if Good then
                  Read_Unit (Unit_File, Unit_Phase_One, False, Source, Stem, P, Obj, Info,
                             Main_Functions, Main_Procedures, Evidence, Unit_Checksum, Unit_Release, Good);
                  Evidence.Complete_Units := Good and then Main_Checksum = Unit_Checksum
                    and then Main_Release.Data (1 .. Main_Release.Last) = Unit_Release.Data (1 .. Unit_Release.Last)
                    and then (for all R in 0 .. Info.Routine_Count =>
                      (if (for some T in 1 .. Info.Protected_Routine_Count => Evidence.Calls (R) (T))
                       then Evidence.Locks (R)));
                  if Evidence.Complete_Units then Read_Model (Model, Source, Info, Evidence); end if;
               end if;
            end if;
         end;
      end if;
      Last_Receipt := Evidence;
      Result := Assessment (Info, Main_Procedures, Main_Own_Direct_Uses, Evidence);
   end Assess;
end Silver_Protected_Report_Evidence;
