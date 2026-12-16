package Protected_Example is
   pragma SPARK_Mode (On);
   protected Counter is
      procedure Increment;
   private
      Value : Integer range 0 .. 100 := 0;
   end Counter;
   task Producer;
   task Other;
end Protected_Example;
