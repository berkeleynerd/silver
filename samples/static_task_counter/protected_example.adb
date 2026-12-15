package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Counter is
      procedure Increment is
      begin
         if Value < 100 then
            Value := Value + 1;
         end if;
      end Increment;
      procedure Decrement is
      begin
         if Value > 0 then
            Value := Value - 1;
         end if;
      end Decrement;
   end Counter;
   task body Producer is
   begin
      loop
         Counter.Increment;
      end loop;
   end Producer;
   task body Consumer is
   begin
      loop
         Counter.Decrement;
      end loop;
   end Consumer;
end Protected_Example;
