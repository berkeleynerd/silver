with Protected_Example, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Result : Integer := 0;
begin
   Result := Protected_Example.Counter.Read;
   Silver_IO.Put_Line (Integer'Image (Protected_Example.Counter.Read));
   for I in 1 .. 105 loop
      Protected_Example.Step;
   end loop;
   Protected_Example.Snapshot (Result);
   Silver_IO.Put_Line (Integer'Image (Result));
   Protected_Example.Counter.Increment;
   Result := Protected_Example.Counter.Read;
   Silver_IO.Put_Line (Integer'Image (Result));
end Main;
