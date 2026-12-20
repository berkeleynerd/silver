with Ada.Unchecked_Deallocation;

package body Positions with SPARK_Mode is
   procedure Advance (P : in out Position) is
   begin
      if P.Within < Offset'Last then
         P.Within := P.Within + 1;
      else
         P.Within := 0;
         if P.Block < Block_Number'Last then
            P.Block := P.Block + 1;
         else
            P.Groups := new Cell'(Previous => P.Groups);
            P.Block := 0;
         end if;
      end if;
   end Advance;

   procedure Free is new Ada.Unchecked_Deallocation (Cell, Chain);

   procedure Reset (P : in out Position) is
   begin
      while P.Groups /= null loop
         pragma Loop_Variant (Static => (Decreases => Depth (P.Groups)));
         declare
            Head : Chain := P.Groups;
         begin
            P.Groups := Head.Previous;
            Head.Previous := null;
            Free (Head);
         end;
      end loop;
      P.Block := 0;
      P.Within := 0;
   end Reset;
end Positions;
