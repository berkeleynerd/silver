package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Gate is
      procedure Signal is
      begin
         if not Pending then
            Value := 42;
            Pending := True;
         end if;
      end Signal;
      entry Take when Pending is
      begin
         if Value > 0 then
            Value := Value - 1;
         end if;
         Pending := False;
      end Take;
   end Gate;
   task body Producer is
   begin
      loop
         Gate.Signal;
      end loop;
   end Producer;
   task body Consumer is
   begin
      loop
         Gate.Take;
      end loop;
   end Consumer;
end Protected_Example;
