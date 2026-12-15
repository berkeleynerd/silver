package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Checkpoint is
      procedure Step_A is
      begin
         if not A_Ready then
            A_Part := not A_Part;
            if B_Ready then
               B_Ready := False;
            else
               A_Ready := True;
            end if;
         end if;
      end Step_A;

      procedure Step_B is
      begin
         if not B_Ready then
            B_Part := not B_Part;
            if A_Ready then
               A_Ready := False;
            else
               B_Ready := True;
            end if;
         end if;
      end Step_B;
   end Checkpoint;

   task body Worker_A is
   begin
      loop
         Checkpoint.Step_A;
      end loop;
   end Worker_A;

   task body Worker_B is
   begin
      loop
         Checkpoint.Step_B;
      end loop;
   end Worker_B;
end Protected_Example;
