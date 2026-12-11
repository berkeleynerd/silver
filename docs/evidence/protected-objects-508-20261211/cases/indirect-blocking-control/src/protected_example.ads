package Protected_Example is
   pragma SPARK_Mode (On);
   procedure Emit;
   protected Counter is
      procedure Increment;
      function Read return Integer;
   private
      Value : Integer range 0 .. 100 := 0;
   end Counter;
   procedure Step;
   procedure Snapshot (Result : out Integer);
end Protected_Example;
