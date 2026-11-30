with Silver_IO;

procedure Main is
   pragma SPARK_Mode (On);

   subtype Factor is Integer range -1000 .. 1000;
   subtype Product is Integer range -1000000 .. 1000000;

   function Multiply (Left : in Factor; Right : in Factor) return Product
     is (Left * Right);
begin
   Silver_IO.Put_Line (Integer'Image (Multiply (6, 7)));
   Silver_IO.Put_Line (Integer'Image (Multiply (-6, 7)));
   Silver_IO.Put_Line (Integer'Image (Multiply (-6, -7)));
   Silver_IO.Put_Line (Integer'Image (Multiply (0, 7)));
   Silver_IO.Put_Line (Integer'Image (Multiply (1000, -1000)));
end Main;
