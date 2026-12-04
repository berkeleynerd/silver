package Ops is
   pragma SPARK_Mode (On);
   subtype Small is Integer range -10 .. 10;
   subtype Sum_Result is Integer range -20 .. 20;
   function Read return Small;
   function Expression (X : in Small) return Sum_Result;
   function Ordinary (X : in Small) return Sum_Result;
   function Unused (X : in Small) return Boolean;
end Ops;
