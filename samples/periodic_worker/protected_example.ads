package Protected_Example is
   pragma SPARK_Mode (On);
   protected Gate is
      procedure Signal;
   private
      Pending : Boolean := False;
   end Gate;
   task Producer;
end Protected_Example;
