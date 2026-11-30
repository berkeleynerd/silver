pragma SPARK_Mode (On);
package Ops is
   subtype Small is Integer range -10 .. 10;
   C : constant Integer := 1 + 2 + 3;
   function Value (A : in Small; B : in Small; C : in Small) return Integer;
end Ops;
