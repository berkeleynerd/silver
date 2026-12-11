package body Metering is
   pragma SPARK_Mode (On);
   protected body Counter is
      procedure Step is
      begin
         if Value < 2 then
            Value := Value + 1;
         end if;
      end Step;
      function Read return Integer is
      begin
         return Value;
      end Read;
   end Counter;
   procedure Twice is
   begin
      Counter.Step;
      Counter.Step;
   end Twice;
end Metering;
