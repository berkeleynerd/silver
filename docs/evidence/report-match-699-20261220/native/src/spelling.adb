package body Spelling with SPARK_Mode is
   function Matches
     (Source, Text : String; Owner : Positive;
      Item : Declaration; Field : Span) return Boolean
   is
   begin
      if not Ready (Source'Length, Text'Length, Owner, Item, Field)
        or else Text (Field.First + (Field.Count - 1)) /= '"'
      then
         return False;
      end if;

      for J in 0 .. Prefix'Length - 1 loop
         if Fold (Text (Field.First + J)) /= Fold (Prefix (J + 1)) then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 0 .. J =>
              Fold (Text (Field.First + K)) = Fold (Prefix (K + 1)));
      end loop;

      for J in 0 .. Item.Name.Count - 1 loop
         if Fold (Text (Field.First + (Prefix'Length + J))) /=
           Fold (Source (Item.Name.First + J))
         then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 0 .. J =>
              Fold (Text (Field.First + (Prefix'Length + K))) =
              Fold (Source (Item.Name.First + K)));
      end loop;
      return True;
   end Matches;
end Spelling;
