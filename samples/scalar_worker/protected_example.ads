package Protected_Example is
   pragma SPARK_Mode (On);
   protected Gate is
      procedure Offer;
      entry Take (Command : out Integer);
      procedure Claim (Player : in Integer);
   private
      Pending : Boolean := False;
      Code : Integer := 102;
      Owner : Integer range 0 .. 2 := 0;
   end Gate;
   function Decode (Command : in Integer) return Integer;
   task Feeder;
   task Worker;
end Protected_Example;
