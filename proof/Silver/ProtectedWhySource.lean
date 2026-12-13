module

public import Silver.ProtectedWhyOrder
public import Silver.AssessmentBodySource
public import Silver.ApplicationReportMetadataBodySource
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The same ordered marks drive Cursor.matching and the Ada constant.
Only the line wrapping depends on the source presentation. -/
def Mark.name : Mark → List Char
  | .leftArray => driver_chars% "Left_Array"
  | .rightArray => driver_chars% "Right_Array"
  | .leftObject => driver_chars% "Left_Object"
  | .rightObject => driver_chars% "Right_Object"
  | .comma => driver_chars% "Comma"
  | .nodeNumber => driver_chars% "Node_Number"
  | .assertTag => driver_chars% "Assert_Tag"
  | .locationTag => driver_chars% "Location_Tag"
  | .mainFile => driver_chars% "Main_File"
  | .lineNumber => driver_chars% "Line_Number"
  | .labelTag => driver_chars% "Label_Tag"
  | .annotation => driver_chars% "Annotation"
  | .other => driver_chars% "Other"

def patternSource : List Char :=
  let names := pattern.map Mark.name
  List.intercalate (driver_chars% ",\n      ")
    ([names.take 7, (names.drop 7).take 7, (names.drop 14).take 6, names.drop 20].map
      (List.intercalate (driver_chars% ", ")))

def Tag.literal (tag : Tag) : List Char := ['"'] ++ tag.text.toList ++ ['"']

def source : List Char :=
  driver_chars% r###"   --  GNAT's typed Why input encodes this path to a verification-condition label
   --  as arrays. Tokens inside a quoted Silver literal cannot act as brackets,
   --  commas or AST tags. Node numbers and the check number vary between runs.
   type Mark is (Left_Array, Right_Array, Left_Object, Right_Object, Comma, Node_Number, Assert_Tag, Location_Tag,
                 Main_File, Line_Number, Label_Tag, Annotation, Other);
   type Marks is array (Positive range <>) of Mark;
   Pattern : constant Marks :=
     ("### ++
  patternSource ++
  driver_chars% r###");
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
      Prefix : constant String := "### ++
  Tag.literal .check ++
  driver_chars% r###";
      Kind : constant String := "### ++
  Tag.literal .kind ++
  driver_chars% r###";
      File : constant String := "### ++
  Tag.literal .file ++
  driver_chars% r###";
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
               if Scan.Theory_Field = 0 then Scan.Theory_Tag := Matches (Scan.Token, "### ++
  Tag.literal .theory ++
  driver_chars% r###");
               elsif Scan.Theory_Field = 4 then
                  Scan.Main_Theory := not Scan.Token.Long and then
                    Metadata.Folded (Scan.Token.Data (1 .. Scan.Token.Last)) = "### ++
  Tag.literal .owner ++
  driver_chars% r###";
               end if;
            when 5 =>
               if Scan.Theory_Field = 3 and then Scan.Function_Field = 0 then
                  Scan.Function_Tag := Matches (Scan.Token, "### ++
  Tag.literal .functionDecl ++
  driver_chars% r###");
               end if;
            when 6 =>
               if Scan.Function_Field = 3 and then Scan.Identifier_Field = 0 then
                  Scan.Identifier_Tag := Matches (Scan.Token, "### ++
  Tag.literal .identifier ++
  driver_chars% r###");
               end if;
            when 7 =>
               if Scan.Function_Field = 3 and then Scan.Identifier_Field = 3 then
                  if Scan.Name_Field = 0 then Scan.Name_Tag := Matches (Scan.Token, "### ++
  Tag.literal .name ++
  driver_chars% r###");
                  elsif Scan.Name_Field = 3 then Scan.Def := Matches (Scan.Token, "### ++
  Tag.literal .definition ++
  driver_chars% r###");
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
                (if Matches (Scan.Token, "### ++
  Tag.literal .assertion ++
  driver_chars% r###") then Assert_Tag
                 elsif Matches (Scan.Token, "### ++
  Tag.literal .location ++
  driver_chars% r###") then Location_Tag
                 elsif Matches (Scan.Token, "### ++
  Tag.literal .main ++
  driver_chars% r###") then Main_File
                 elsif Matches (Scan.Token, "### ++
  Tag.literal .label ++
  driver_chars% r###") then Label_Tag
                 elsif Matches (Scan.Token, "### ++
  Tag.literal .annotation ++
  driver_chars% r###") then Annotation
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

"###

def metadataBodySource : List Char :=
  driver_chars% r###"package body Silver_Application_Report_Metadata with SPARK_Mode => On is
   use type Functions.Metadata;
   use type Procedures.Metadata;

   function Position_At
     (Source : String; Unit : Units.Span; Line, Column : Natural) return Natural
   is
      Row, Col : Positive := 1;
   begin
      if Source'First /= 1 or else Source'Length > Units.Max_Source_Length
        or else Unit.After > Source'Length + 1 or else Line = 0 or else Column = 0
      then
         return 0;
      end if;
      for I in Unit.First .. Unit.After - 1 loop
         pragma Loop_Invariant (Row <= 1 + (I - Unit.First));
         pragma Loop_Invariant (Col <= 1 + 8 * (I - Unit.First));
         if Row = Line and then Col = Column
           and then not (Source (I) = ASCII.LF and then I > Unit.First and then Source (I - 1) = ASCII.CR)
         then
            return I;
         end if;
         case Source (I) is
            when ASCII.CR =>
               Row := Row + 1;
               Col := 1;
            when ASCII.LF =>
               if I = Unit.First or else Source (I - 1) /= ASCII.CR then
                  Row := Row + 1;
               end if;
               Col := 1;
            when ASCII.HT => Col := ((Col - 1) / 8 + 1) * 8 + 1;
            when others => Col := Col + 1;
         end case;
      end loop;
      return 0;
   end Position_At;

   function Function_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Functions.Metadata is
     (if Count = 0 then
        (Functions.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Function_Parameters (Info))
      elsif Info.Routines (Count).Kind = Packages.Function_Routine then
        Functions.Append
          (Function_Model (Info, Count - 1), Function_View (Info.Routines (Count)))
      else Function_Model (Info, Count - 1));

   function Procedure_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Procedures.Metadata is
     (if Count = 0 then
        (Procedures.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Procedure_Parameters (Info))
      elsif Info.Routines (Count).Kind = Packages.Procedure_Routine then
        Procedures.Append
          (Procedure_Model (Info, Count - 1), Procedure_View (Info.Routines (Count)))
      else Procedure_Model (Info, Count - 1));

   function Owned_Functions (Info : Packages.Metadata) return Functions.Metadata is
      Result : Functions.Metadata :=
        (Functions.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Function_Parameters (Info));
   begin
      for I in 1 .. Info.Routine_Count loop
         pragma Loop_Invariant (Result.Count < I);
         pragma Loop_Invariant (Static => Result = Function_Model (Info, I - 1));
         if Info.Routines (I).Kind = Packages.Function_Routine then
            Result := Functions.Append (Result, Function_View (Info.Routines (I)));
         end if;
      end loop;
      return Result;
   end Owned_Functions;

   function Owned_Procedures (Info : Packages.Metadata) return Procedures.Metadata is
      Result : Procedures.Metadata :=
        (Procedures.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Procedure_Parameters (Info));
   begin
      for I in 1 .. Info.Routine_Count loop
         pragma Loop_Invariant (Result.Count < I);
         pragma Loop_Invariant (Static => Result = Procedure_Model (Info, I - 1));
         if Info.Routines (I).Kind = Packages.Procedure_Routine then
            Result := Procedures.Append (Result, Procedure_View (Info.Routines (I)));
         end if;
      end loop;
      return Result;
   end Owned_Procedures;
end Silver_Application_Report_Metadata;
"###

theorem metadata_body_exact :
    Source.applicationReportMetadataBody = String.ofList metadataBodySource := by
  kernel_exact (Eq.refl Source.applicationReportMetadataBody)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
