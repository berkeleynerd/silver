pragma SPARK_Mode (On);
package body Ops is
   function Value (A : in Small; B : in Small; C : in Small) return Integer is
   begin return A + B - C; end Value;
end Ops;
