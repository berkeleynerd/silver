package Protected_Example is
   pragma SPARK_Mode (On);
   protected Checkpoint is
      procedure Step_A;
      procedure Step_B;
   private
      A_Ready : Boolean := False;
      B_Ready : Boolean := False;
      A_Part  : Boolean := False;
      B_Part  : Boolean := False;
   end Checkpoint;

   task Worker_A;
   task Worker_B;
end Protected_Example;
