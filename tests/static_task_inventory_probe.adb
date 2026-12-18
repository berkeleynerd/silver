with Ada.Command_Line;
with Ada.Text_IO;
with Silver_Application_Units;
with Silver_Output_Profile;
with Silver_Package_Bindings;
with Silver_Static_Tasks;

procedure Static_Task_Inventory_Probe is
   package Units renames Silver_Application_Units;
   package Packages renames Silver_Package_Bindings;
   package Profile renames Silver_Output_Profile;
   package Tasks renames Silver_Static_Tasks;
   use type Profile.Task_Inventory;

   Source : constant Units.Bundle := Units.Pack
     (Ada.Command_Line.Argument (1), Ada.Command_Line.Argument (2), Ada.Command_Line.Argument (3));

   procedure Put (Name : Packages.Name_Span) is
   begin
      Ada.Text_IO.Put (Name.First'Image & Name.After'Image);
   end Put;

   procedure Show_Finite is
      Analysis : constant Profile.Analysis_Result := Profile.Analyze (Source);
   begin
      Ada.Text_IO.Put_Line ("FINITE " & Analysis.Accepted'Image);
      if Analysis.Accepted then
         Ada.Text_IO.Put_Line ("MAIN ACQUISITION " & Analysis.Package_Info.Main_Acquires_Protected'Image);
         Ada.Text_IO.Put ("MAIN CALLS");
         for Id in 1 .. Analysis.Package_Info.Routine_Count loop
            if Analysis.Package_Info.Main_Direct_Callees (Id) then
               Ada.Text_IO.Put (Id'Image);
            end if;
         end loop;
         Ada.Text_IO.New_Line;
      end if;
   end Show_Finite;

   procedure Show_Inventory is
      Inventory : constant Profile.Task_Inventory := Profile.Inspect_Tasks (Source);
      Info : Packages.Metadata renames Inventory.Package_Info;
   begin
      Ada.Text_IO.Put_Line ("TASKS" & Inventory.Workers.Count'Image);
      if Inventory.Workers.Count = 0 then
         pragma Assert (Inventory = Profile.No_Tasks);
         return;
      end if;
      Ada.Text_IO.Put ("MAIN");
      Put (Info.Main_Name);
      Ada.Text_IO.New_Line;
      Ada.Text_IO.Put ("PROTECTED");
      Put (Info.Protected_Object);
      Put (Info.Protected_Body_Name);
      Ada.Text_IO.Put_Line (Info.Protected_State_Count'Image);
      for Id in 1 .. Info.Protected_Routine_Count loop
         Ada.Text_IO.Put ("OPERATION" & Id'Image);
         Put (Info.Routines (Id).Spec_Name);
         Put (Info.Routines (Id).Body_Name);
         Ada.Text_IO.New_Line;
      end loop;
      for Id in 1 .. Inventory.Workers.Count loop
         declare
            Item : Tasks.Worker renames Inventory.Workers.Items (Id);
         begin
            Ada.Text_IO.Put ("WORKER" & Id'Image);
            Put (Item.Declaration);
            Put (Item.Completion);
            Put (Item.Closing);
            Put (Item.Object_Name);
            Put (Item.Operation_Name);
            Ada.Text_IO.Put_Line (Item.Target'Image);
            if Item.Scalar.Request.First /= 0 then
               Ada.Text_IO.Put ("SCALAR");
               Put (Item.Scalar.Request);
               Put (Item.Scalar.Candidate);
               Put (Item.Scalar.Take_Actual);
               Put (Item.Scalar.Assignment_Target);
               Put (Item.Scalar.Function_Name);
               Put (Item.Scalar.Function_Actual);
               Put (Item.Scalar.Publish_Object);
               Put (Item.Scalar.Publish_Name);
               Put (Item.Scalar.Publish_Actual);
               Ada.Text_IO.New_Line;
            end if;
            if Item.Timing.Period_MS /= 0 then
               Ada.Text_IO.Put_Line
                 ("PERIOD" & Item.Timing.Period_MS'Image & Item.Timing.Milliseconds'Image
                  & Item.Timing.Margin_Minus'Image & Item.Timing.Seconds'Image
                  & Item.Timing.Period_Minus'Image & Item.Timing.Addition'Image);
            end if;
         end;
      end loop;
   end Show_Inventory;
begin
   if Ada.Command_Line.Argument_Count = 4 and then Ada.Command_Line.Argument (4) = "finite" then
      Show_Finite;
   else
      Show_Inventory;
   end if;
end Static_Task_Inventory_Probe;
