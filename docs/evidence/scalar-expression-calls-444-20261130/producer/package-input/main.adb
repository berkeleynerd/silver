with Ops;
procedure Main is
   pragma SPARK_Mode (On);
   R : Integer := 0;
begin
   R := Ops.Value (2, 3, 4);
end Main;
