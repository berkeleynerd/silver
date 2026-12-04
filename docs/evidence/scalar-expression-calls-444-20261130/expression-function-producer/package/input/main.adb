with Ops;
procedure Main is
   pragma SPARK_Mode (On);
   R : Integer := Ops.Read;
begin
   R := Ops.Expression (X => Ops.Read) + Ops.Read + 1;
   if Ops.Read > 0 then R := Ops.Ordinary (X => Ops.Read); end if;
end Main;
