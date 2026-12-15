package Protected_Example is
   pragma SPARK_Mode (On);
   protected Singleton is
      procedure Set (Item : in Integer);
      function Get return Integer;
   private
      Value : Integer := 0;
   end Singleton;
   procedure Store (Item : in Integer);
   procedure Snapshot (Result : out Integer);
end Protected_Example;
