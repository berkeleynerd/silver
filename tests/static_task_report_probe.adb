with Ada.Command_Line;
with Ada.Text_IO;
with Silver_Application_Report_Metadata;
with Silver_Application_Units;
with Silver_Library_Reports;
with Silver_Names;
with Silver_Output_Profile;
with Silver_Package_Bindings;
with Silver_Report_Reader;

--  Exercise the native .spark policy in isolation. The driver separately
--  checks the ALI and Why evidence before selecting the Main ceiling state.
procedure Static_Task_Report_Probe is
   package Units renames Silver_Application_Units;
   package Metadata renames Silver_Application_Report_Metadata;
   package Reports renames Silver_Library_Reports;

   Sources : constant Units.Bundle := Units.Pack
     (Ada.Command_Line.Argument (3), Ada.Command_Line.Argument (4), Ada.Command_Line.Argument (5));
   Inventory : constant Silver_Output_Profile.Task_Inventory :=
     Silver_Output_Profile.Inspect_Tasks (Sources);
   Info : Silver_Package_Bindings.Metadata renames Inventory.Package_Info;
   Source : constant String := Sources.Pool (1 .. Sources.Used);
   Buffer : String (1 .. 65_536);
   Last : Natural;
   Too_Long, Read, Accepted : Boolean;
begin
   if Inventory.Workers.Count = 0 then
      Ada.Text_IO.Put_Line ("INVALID SOURCE");
      return;
   end if;
   Silver_Report_Reader.Read_Report (Ada.Command_Line.Argument (2), Buffer, Last, Too_Long, Read);
   if not Read or else Too_Long then
      Ada.Text_IO.Put_Line ("READ FAILED");
      return;
   end if;
   if Ada.Command_Line.Argument (1) = "package" then
      Accepted := Reports.Complete_Application_Proof
        (Buffer (1 .. Last), (if Info.Assigned then Reports.Assigned_Output else Reports.Static_Output),
         Source, Metadata.Owned_Functions (Info), Metadata.Owned_Procedures (Info),
         (Metadata.For_Package (Info) with delta Workers => Inventory.Workers));
   elsif Ada.Command_Line.Argument (1) = "main" then
      Accepted := Reports.Complete_Application_Proof
        (Buffer (1 .. Last), Reports.Static_Output, Source, Reports.Empty_Functions, Reports.Empty_Procedures,
         (Metadata.For_Main (Info) with delta
            Workers => Inventory.Workers, Ceiling => Metadata.Not_Required,
            Direct_Uses => Silver_Names.No_Operations, Owner_Direct_Uses => Silver_Names.No_Operations,
            IO_Loaded => False));
   else
      raise Program_Error;
   end if;
   Ada.Text_IO.Put_Line (Accepted'Image);
end Static_Task_Report_Probe;
