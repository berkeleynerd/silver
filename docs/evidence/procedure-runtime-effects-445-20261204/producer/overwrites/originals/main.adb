with Silver_IO, Device;
procedure Main is
   pragma SPARK_Mode (On);
   procedure Local is
   begin
      Silver_IO.Put_Line ("local");
   end Local;
begin
   Local;
   Local;
   Device.Dispatch;
   Device.Dispatch;
end Main;
