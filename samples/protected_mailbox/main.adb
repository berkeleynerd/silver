with Channel, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Status : Boolean := False;
   Item : Integer := 0;
begin
   Channel.Box.Offer (17, Status);
   if Status then
      Channel.Box.Offer (99, Status);
      if not Status then
         Channel.Box.Take (Item, Status);
         if Status then
            Silver_IO.Put_Line (Integer'Image (Item));
         end if;
      end if;
   end if;
   Status := Channel.Box.Occupied;
   if not Status then
      Channel.Box.Take (Item, Status);
      if not Status then
         Silver_IO.Put_Line (Integer'Image (Item));
      end if;
   end if;
end Main;
