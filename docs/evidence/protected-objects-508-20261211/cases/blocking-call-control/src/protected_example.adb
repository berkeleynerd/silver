with Silver_IO;
package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Counter is
      procedure Increment is
      begin
         Silver_IO.Put_Line ("inside protected action");
         if Value < 100 then
            Value := (Value + 1);
         end if;
      end Increment;
      function Read return Integer is
      begin
         return Value;
      end Read;
   end Counter;
   procedure Step is
   begin
      Counter.Increment;
   end Step;
   procedure Snapshot (Result : out Integer) is
   begin
      Result := Counter.Read;
   end Snapshot;
end Protected_Example;
