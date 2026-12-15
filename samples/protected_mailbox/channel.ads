package Channel is
   pragma SPARK_Mode (On);
   protected Box is
      procedure Offer (Item : in Integer; Stored : out Boolean);
      procedure Take (Item : out Integer; Found : out Boolean);
      function Occupied return Boolean;
   private
      Value : Integer := 0;
      Full : Boolean := False;
   end Box;
end Channel;
