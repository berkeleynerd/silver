with Silver_Arguments, Device;
procedure Main is
   pragma SPARK_Mode (On);
   Arg : constant String := Silver_Arguments.First_Or_Default ("");
begin
   Device.Dispatch;
   Device.Dispatch;
end Main;
