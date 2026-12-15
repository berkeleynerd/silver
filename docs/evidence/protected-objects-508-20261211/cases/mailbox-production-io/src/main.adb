with Protected_Example, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Result : Integer := 0;
   Occupied : Boolean := False;
begin
   Protected_Example.Snapshot (Result, Occupied);
   Silver_IO.Put_Line (Integer'Image (Result));
   if Occupied then
      Silver_IO.Put_Line ("TRUE");
   else
      Silver_IO.Put_Line ("FALSE");
   end if;
   Protected_Example.Store (Integer'Last);
   Protected_Example.Mailbox.Put (Integer'First);
   Protected_Example.Snapshot (Result, Occupied);
   Silver_IO.Put_Line (Integer'Image (Result));
   if Occupied then
      Silver_IO.Put_Line ("TRUE");
   else
      Silver_IO.Put_Line ("FALSE");
   end if;
   Protected_Example.Mailbox.Clear;
   Protected_Example.Snapshot (Result, Occupied);
   Silver_IO.Put_Line (Integer'Image (Result));
   if Occupied then
      Silver_IO.Put_Line ("TRUE");
   else
      Silver_IO.Put_Line ("FALSE");
   end if;
   Protected_Example.Store (Integer'First);
   Result := Protected_Example.Mailbox.Read;
   Occupied := Protected_Example.Mailbox.Is_Full;
   Silver_IO.Put_Line (Integer'Image (Result));
   if Occupied then
      Silver_IO.Put_Line ("TRUE");
   else
      Silver_IO.Put_Line ("FALSE");
   end if;
end Main;
