with Ada.Command_Line;
with Ada.Text_IO;
with Silver_Application_Units;
with Silver_Output_Profile;
with Silver_Static_Task_Evidence;

procedure Static_Task_Evidence_Probe is
   package Units renames Silver_Application_Units;
   package Profile renames Silver_Output_Profile;
   type Mode is (Original, High_Bounds, Missing_Target, Swapped_Targets, Wrong_Closing, Main_Lock);
   Directory : constant String := Ada.Command_Line.Argument (1);
   Stem : constant String := Ada.Command_Line.Argument (2);
   Source : constant Units.Bundle := Units.Pack
     (Ada.Command_Line.Argument (3), Ada.Command_Line.Argument (4), Ada.Command_Line.Argument (5));
   Control : constant Mode := Mode'Value (Ada.Command_Line.Argument (6));
   Inventory : Profile.Task_Inventory := Profile.Inspect_Tasks (Source);
   Complete : Boolean;

   function At_Upper_Bound (Value : String) return String is
      Result : constant String (Positive'Last - (Value'Length - 1) .. Positive'Last) := Value;
   begin
      return Result;
   end At_Upper_Bound;
begin
   if Inventory.Workers.Count = 0 then
      raise Program_Error with "test fixture failed task inventory";
   end if;
   case Control is
      when Original | High_Bounds => null;
      when Missing_Target => Inventory.Workers.Items (1).Target := 0;
      when Swapped_Targets =>
         Inventory.Workers.Items (1).Target := 2;
         Inventory.Workers.Items (2).Target := 1;
      when Wrong_Closing =>
         Inventory.Workers.Items (1).Closing := Inventory.Workers.Items (2).Closing;
      when Main_Lock => Inventory.Package_Info.Main_Acquires_Protected := True;
   end case;
   if Control = High_Bounds then
      Silver_Static_Task_Evidence.Assess
        (At_Upper_Bound (Directory), At_Upper_Bound (Stem), Source.Pool (1 .. Source.Used),
         Inventory.Package_Info, Inventory.Workers, Complete);
   else
      Silver_Static_Task_Evidence.Assess
        (Directory, Stem, Source.Pool (1 .. Source.Used), Inventory.Package_Info, Inventory.Workers, Complete);
   end if;
   Ada.Text_IO.Put_Line (Complete'Image);
end Static_Task_Evidence_Probe;
