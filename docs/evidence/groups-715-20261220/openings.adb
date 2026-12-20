with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Silver_Output_Profile;
with Silver_Scalar_Expressions;

procedure Openings is
   use Ada.Command_Line;
   use Ada.Text_IO;
   Mode : constant String := Argument (1);
   Text : constant String := Argument (2);
begin
   if Mode = "run" then
      declare
         Result : constant Silver_Scalar_Expressions.Opening_Run :=
           Silver_Scalar_Expressions.Read_Openings (Text, 1);
      begin
         Put_Line ("run" & Result.Position'Image & Result.Additional'Image);
      end;
   elsif Mode = "leading" or else Mode = "nested" then
      Put_Line (Silver_Output_Profile.Probe (Text, Mode = "leading")'Image);
   elsif Mode = "main" then
      Put_Line (Silver_Output_Profile.Accepts (Text)'Image);
   else
      raise Program_Error;
   end if;
exception
   when E : Constraint_Error =>
      Put_Line ("raised " & Ada.Exceptions.Exception_Message (E));
end Openings;
