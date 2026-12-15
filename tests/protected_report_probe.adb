with Ada.Command_Line;
with Ada.Streams.Stream_IO;
with Ada.Text_IO;
with Silver_Application_Units;
with Silver_Application_Report_Metadata;
with Silver_Library_Reports;
with Silver_Output_Profile;
with Silver_Protected_Report_Evidence;

procedure Protected_Report_Probe is
   package Units renames Silver_Application_Units;
   package Metadata renames Silver_Application_Report_Metadata;
   package Reports renames Silver_Library_Reports;
   Source : constant Units.Bundle := Units.Pack
     (Ada.Command_Line.Argument (2), Ada.Command_Line.Argument (3), Ada.Command_Line.Argument (4));
   Analysis : constant Silver_Output_Profile.Analysis_Result := Silver_Output_Profile.Analyze (Source);
   Text : constant String := Source.Pool (1 .. Source.Used);
   Directory : constant String := Ada.Command_Line.Argument (1);
   Main_Context : Metadata.Context :=
     (Metadata.For_Main (Analysis.Package_Info) with delta Direct_Uses => Analysis.Main_Direct_Uses,
      Owner_Direct_Uses => Analysis.Main_Own_Direct_Uses, IO_Loaded => Analysis.Main_IO_Loaded);
   Package_File : constant String := Metadata.Package_File (Text, Main_Context);
   Package_Stem : constant String :=
     (if Package_File'Length >= 4 then Package_File (Package_File'First .. Package_File'Last - 4) else "");

   function Read (Path : String) return String is
      use Ada.Streams;
      use type Stream_Element_Offset;
      F : Stream_IO.File_Type;
   begin
      Stream_IO.Open (F, Stream_IO.In_File, Path);
      declare
         Bytes : Stream_Element_Array (1 .. Stream_Element_Offset (Stream_IO.Size (F)));
         Last : Stream_Element_Offset;
         Result : String (1 .. Natural (Bytes'Length));
      begin
         Stream_IO.Read (F, Bytes, Last);
         Stream_IO.Close (F);
         pragma Assert (Last = Bytes'Last);
         for I in Bytes'Range loop Result (Natural (I)) := Character'Val (Bytes (I)); end loop;
         return Result;
      end;
   end Read;

   function Kind (Assigned : Boolean; Arguments : Boolean := False) return Reports.Application_Kind is
     (if Arguments then (if Assigned then Reports.Selected_Output else Reports.Argument_Output)
      elsif Assigned then Reports.Assigned_Output else Reports.Static_Output);

   function At_Upper_Bound (Value : String) return String is
      Result : constant String (Positive'Last - (Value'Length - 1) .. Positive'Last) := Value;
   begin
      return Result;
   end At_Upper_Bound;
begin
   if not Analysis.Accepted then Ada.Text_IO.Put_Line ("REJECTED"); return; end if;
   if Ada.Command_Line.Argument_Count = 5 and then Ada.Command_Line.Argument (5) = "high-bounds" then
      Silver_Protected_Report_Evidence.Assess
        (At_Upper_Bound (Directory), At_Upper_Bound (Package_Stem), Text, Analysis.Package_Info,
         Analysis.Main_Functions, Analysis.Main_Procedures, Analysis.Main_Own_Direct_Uses, Main_Context.Ceiling);
   else
      Silver_Protected_Report_Evidence.Assess
        (Directory, Package_Stem, Text, Analysis.Package_Info, Analysis.Main_Functions,
         Analysis.Main_Procedures, Analysis.Main_Own_Direct_Uses, Main_Context.Ceiling);
   end if;
   Ada.Text_IO.Put_Line (Main_Context.Ceiling'Image);
   Ada.Text_IO.Put_Line (Boolean'Image (Reports.Complete_Application_Proof
     (Read (Directory & "/main~1.spark"), Kind (Analysis.Uses_Assignment, Analysis.Uses_Arguments), Text,
      Analysis.Main_Functions, Analysis.Main_Procedures, Main_Context)));
   Ada.Text_IO.Put_Line (Boolean'Image (Reports.Complete_Application_Proof
     (Read (Directory & "/" & Package_Stem & "~1.spark"), Kind (Analysis.Package_Info.Assigned), Text,
      Metadata.Owned_Functions (Analysis.Package_Info), Metadata.Owned_Procedures (Analysis.Package_Info),
      Metadata.For_Package (Analysis.Package_Info))));
end Protected_Report_Probe;
