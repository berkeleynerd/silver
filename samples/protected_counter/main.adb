with Metering, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Captured : Integer := 0;
begin
   Metering.Twice;
   Metering.Counter.Step;
   Captured := Metering.Counter.Read;
   Silver_IO.Put_Line (Integer'Image (Captured));
end Main;
