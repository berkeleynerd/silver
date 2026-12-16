package Protected_Example is
   pragma SPARK_Mode (On);
   protected Gate is
      procedure Signal;
      entry Take;
   private
      Value : Integer range 0 .. 100 := 0;
      Pending : Boolean := False;
   end Gate;
   task Producer;
   task Consumer;
end Protected_Example;
