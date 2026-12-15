with Protected_Example, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Result : Integer := 0;
begin
   Result := Protected_Example.Singleton.Get;
   Silver_IO.Put_Line (Integer'Image (Result));
   Protected_Example.Store (42);
   Protected_Example.Snapshot (Result);
   Silver_IO.Put_Line (Integer'Image (Result));
   Protected_Example.Singleton.Set (Integer'First);
   Result := Protected_Example.Singleton.Get;
   Silver_IO.Put_Line (Integer'Image (Result));
end Main;
