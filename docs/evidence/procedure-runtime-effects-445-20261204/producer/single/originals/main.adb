with Silver_IO, Silver_Arguments;
use Silver_IO, Silver_Arguments;
procedure Main is
   pragma SPARK_Mode (On);
   Arg : constant String := First_Or_Default ("");
   procedure Quiet is
   begin
      null;
   end Quiet;
   procedure Echo (N : in Integer) is
   begin
      Put ("v=" & Integer'Image (N));
      Put_Line ("!");
   end Echo;
   procedure Gate (At_Entry : in Boolean) is
   begin
      if Input_Is_Valid then
         if At_Entry then
            Echo (7);
         else
            Quiet;
         end if;
      else
         Reject;
      end if;
   end Gate;
   procedure Uncalled is
   begin
      Put_Line ("unused");
   end Uncalled;
   procedure Wrapper is
   begin
      Gate (True);
      Gate (True);
   end Wrapper;
begin
   Wrapper;
end Main;
