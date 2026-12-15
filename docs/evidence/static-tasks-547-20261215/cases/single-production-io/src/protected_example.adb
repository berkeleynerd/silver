package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Counter is
      procedure Increment is
      begin
         if Value < 100 then
            Value := Value + 1;
         end if;
      end Increment;
   end Counter;
   task body Producer is
   begin
      loop
         Counter.Increment;
      end loop;
   end Producer;
end Protected_Example;
