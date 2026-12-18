with Ada.Real_Time;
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
      use type Ada.Real_Time.Time;
      Period : constant Ada.Real_Time.Time_Span := Ada.Real_Time.Milliseconds (100);
      Next : Ada.Real_Time.Time := Ada.Real_Time.Clock;
   begin
      loop
         if Next <= Ada.Real_Time.Time_Last - Ada.Real_Time.Seconds (15811200) - Period then
            Next := Next + Period;
            delay until Next;
            Gate.Signal;
         end if;
      end loop;
   end Producer;
   task body Consumer is
   begin
      loop
         Gate.Take;
      end loop;
   end Consumer;
end Protected_Example;
