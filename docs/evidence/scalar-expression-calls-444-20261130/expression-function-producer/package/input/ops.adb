package body Ops is
   pragma SPARK_Mode (On);
   State : Small := 1;
   function Read return Small is (State);
   function Expression (X : in Small) return Sum_Result is (X + Read);
   function Ordinary (X : in Small) return Sum_Result is
   begin return X + Read; end Ordinary;
   function Unused (X : in Small) return Boolean is (Read > X);
end Ops;
