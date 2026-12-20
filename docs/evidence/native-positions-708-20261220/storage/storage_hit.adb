--  Inserted after a true equality in the private Procedure_Declaration_At.
--  Leave the short-circuit rejection in force.
with Ada.Text_IO;
function Storage_Hit
  (Which : String; Count, Parameters, First, After : Natural;
   Arguments : Boolean) return Boolean
is
begin
   Ada.Text_IO.Put_Line ("guard " & Which & Count'Image & Parameters'Image &
     First'Image & After'Image & " " & Arguments'Image);
   return True;
end Storage_Hit;
