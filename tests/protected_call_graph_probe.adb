with Ada.Command_Line;
with Ada.Text_IO;
with Silver_Application_Units;
with Silver_Output_Profile;
with Silver_Package_Bindings;

procedure Protected_Call_Graph_Probe is
   package Packages renames Silver_Package_Bindings;
   Source : constant Silver_Application_Units.Bundle := Silver_Application_Units.Pack
     (Ada.Command_Line.Argument (1), Ada.Command_Line.Argument (2), Ada.Command_Line.Argument (3));
   Analysis : constant Silver_Output_Profile.Analysis_Result := Silver_Output_Profile.Analyze (Source);

   procedure Put_Row (Owner : Natural; Callees : Packages.Routine_Set) is
   begin
      Ada.Text_IO.Put (Owner'Image);
      for Id in Callees'Range loop
         if Callees (Id) then
            Ada.Text_IO.Put (Id'Image);
         end if;
      end loop;
      Ada.Text_IO.New_Line;
   end Put_Row;
begin
   if not Analysis.Accepted then
      Ada.Text_IO.Put_Line ("rejected");
      Ada.Command_Line.Set_Exit_Status (Ada.Command_Line.Failure);
      return;
   end if;
   Put_Row (0, Analysis.Package_Info.Main_Direct_Callees);
   for Id in 1 .. Analysis.Package_Info.Routine_Count loop
      Put_Row (Id, Analysis.Package_Info.Routines (Id).Direct_Callees);
   end loop;
end Protected_Call_Graph_Probe;
