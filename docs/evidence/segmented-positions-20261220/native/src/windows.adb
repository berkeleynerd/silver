package body Windows with SPARK_Mode is
   procedure Refill (W : in out Window; What : Event; Chunk : String) is
   begin
      W.Status := After (W.Status, What, Chunk);
      W.Used := 0;
      W.Filled := 0;
      if W.Status = Reading then
         W.Filled := Chunk'Length;
         W.Bytes (1 .. W.Filled) := Chunk;
      end if;
   end Refill;

   procedure Take (W : in out Window; P : in out Position; Item : out Character)
   is
   begin
      W.Used := W.Used + 1;
      Item := W.Bytes (W.Used);
      Advance (P);
   end Take;

   procedure Feed
     (W : in out Window; P : in out Position; What : Event; Chunk : String;
      Echo : out Buffer; Count : out Size)
   is
      Start : constant Big_Natural := Index (P) with Ghost => Static;
   begin
      Refill (W, What, Chunk);
      Count := W.Filled;
      Echo := (others => Character'First);
      for I in 1 .. Count loop
         Take (W, P, Echo (I));
         pragma Loop_Invariant (W.Status = Reading and W.Filled = Count);
         pragma Loop_Invariant (W.Used = I and W.Bytes = W.Bytes'Loop_Entry);
         pragma Loop_Invariant (Echo (1 .. I) = W.Bytes (1 .. I));
         pragma Loop_Invariant
           (Static => Index (P) = Start + To_Big_Integer (I));
      end loop;
   end Feed;
end Windows;
