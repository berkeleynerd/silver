package Metering is
   pragma SPARK_Mode (On);
   protected Counter is
      procedure Step;
      function Read return Integer;
   private
      Value : Integer range 0 .. 2 := 0;
   end Counter;
   procedure Twice;
end Metering;
