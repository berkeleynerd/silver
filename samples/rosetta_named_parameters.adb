with Silver_IO;

procedure Main is
   pragma SPARK_Mode (On);

   subtype Small is Integer range -100 .. 100;
   subtype Difference is Integer range -200 .. 200;

   function Subtract
     (Left : in Small;
      Right : in Small) return Difference
   is
   begin
      return (Left - Right);
   end Subtract;

   function Keep (Value : in Difference) return Difference is (Value);
begin
   Silver_IO.Put_Line ("Positional:" & Integer'Image (Subtract (5, 3)));

   Silver_IO.Put_Line
     ("Named, reordered:" & Integer'Image (Subtract (Right => 3, Left => 5)));

   Silver_IO.Put_Line ("Mixed:" & Integer'Image (Subtract (5, Right => 3)));

   Silver_IO.Put_Line
     ("Reversed values:" & Integer'Image (Subtract (Right => 5, Left => 3)));

   -- The inner function's entire Difference range fits Keep's formal.
   Silver_IO.Put_Line
     ("Nested:" & Integer'Image (Keep (Value => Subtract (Left => 5, Right => 3))));
end Main;
