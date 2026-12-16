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
   task body Other is
   begin
      loop
         Counter.Increment;
      end loop;
   end Other;
end Protected_Example;
