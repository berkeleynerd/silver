package Protected_Example is
   pragma SPARK_Mode (On);
   protected Singleton is
      procedure Set (Item : Integer);
      function Get return Integer;
   private
      Value : Integer := 0;
   end Singleton;
   procedure Store (Item : Integer);
   procedure Snapshot (Result : out Integer);
end Protected_Example;
