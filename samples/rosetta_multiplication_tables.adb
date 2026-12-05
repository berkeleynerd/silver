with Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   subtype Cell_Value is Integer range 1 .. 144;

   procedure Show (Value : in Cell_Value) is
   begin
      if Value < 10 then
         Silver_IO.Put ("  ");
      elsif Value < 100 then
         Silver_IO.Put (" ");
      end if;
      Silver_IO.Put (Integer'Image (Value));
   end Show;

   procedure End_Row is
   begin
      Silver_IO.Put_Line ("");
   end End_Row;

begin
   Silver_IO.Put ("    ");
   for Column in 1 .. 12 loop
      Show (Column);
   end loop;
   End_Row;
   for Row in 1 .. 12 loop
      Show (Row);
      for Column in 1 .. 12 loop
         if Column < Row then
            Silver_IO.Put ("    ");
         else
            Show (Row * Column);
         end if;
      end loop;
      End_Row;
   end loop;
end Main;
