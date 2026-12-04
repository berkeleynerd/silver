with Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);

   procedure Show_Boolean (Value : in Boolean) is
   begin
      if Value then
         Silver_IO.Put ("true");
      else
         Silver_IO.Put ("false");
      end if;
   end Show_Boolean;

   procedure Logical_Operations (A : in Boolean; B : in Boolean) is
   begin
      Silver_IO.Put ("A=");
      Show_Boolean (A);
      Silver_IO.Put (" B=");
      Show_Boolean (B);
      Silver_IO.Put (" and=");
      Show_Boolean (A and B);
      Silver_IO.Put (" or=");
      Show_Boolean (A or B);
      Silver_IO.Put (" not A=");
      Show_Boolean (not A);
      Silver_IO.Put (" xor=");
      Show_Boolean (A xor B);
      Silver_IO.Put_Line ("");
   end Logical_Operations;

begin
   Logical_Operations (False, False);
   Logical_Operations (False, True);
   Logical_Operations (True, False);
   Logical_Operations (True, True);
end Main;
