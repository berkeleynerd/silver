package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Singleton is
      procedure Set (Item : in Integer) is
      begin
         Value := Item;
      end Set;
      function Get return Integer is
      begin
         return Value;
      end Get;
   end Singleton;
   procedure Store (Item : in Integer) is
   begin
      Singleton.Set (Item);
   end Store;
   procedure Snapshot (Result : out Integer) is
   begin
      Result := Singleton.Get;
   end Snapshot;
end Protected_Example;
