with Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);

   function Pickup (Owner : in Integer; Claimant : in Integer) return Integer is
      Result : Integer := 0;
   begin
      if Owner = 0 and then Claimant >= 1 and then Claimant <= 2 then
         Result := Claimant;
      else
         Result := Owner;
      end if;
      return Result;
   end Pickup;

   After : Integer := 0;
begin
   for Before in 0 .. 2 loop
      for Player in -1 .. 3 loop
         After := Pickup (Before, Player);
         Silver_IO.Put_Line (Integer'Image (Before) & "," &
                             Integer'Image (Player) & "," & Integer'Image (After));
      end loop;
   end loop;
end Main;
