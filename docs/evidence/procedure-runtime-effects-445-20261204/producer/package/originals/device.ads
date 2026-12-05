package Device is
   pragma SPARK_Mode (On);
   procedure Echo (N : in Integer);
   procedure Gate (At_Entry : in Boolean);
   procedure Uncalled;
   procedure Dispatch;
end Device;
