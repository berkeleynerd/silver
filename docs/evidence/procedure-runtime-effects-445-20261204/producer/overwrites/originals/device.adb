with Silver_IO;
package body Device is
   pragma SPARK_Mode (On);
   procedure Echo is
   begin
      Silver_IO.Put_Line ("pkg");
   end Echo;
   procedure Quiet is
   begin
      null;
   end Quiet;
   procedure Dispatch is
   begin
      Echo;
      Echo;
   end Dispatch;
end Device;
