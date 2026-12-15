package body Channel is
   pragma SPARK_Mode (On);
   protected body Box is
      procedure Offer (Item : in Integer; Stored : out Boolean) is
      begin
         Stored := not Full;
         if not Full then
            Value := Item;
            Full := True;
         end if;
      end Offer;
      procedure Take (Item : out Integer; Found : out Boolean) is
      begin
         Item := 0;
         Found := Full;
         if Full then
            Item := Value;
            Full := False;
         end if;
      end Take;
      function Occupied return Boolean is
      begin
         return Full;
      end Occupied;
   end Box;
end Channel;
