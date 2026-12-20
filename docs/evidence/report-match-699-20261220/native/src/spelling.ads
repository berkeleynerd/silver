--  Isolated #699 experiment for a local procedure in standalone Main.
--  The caller owns both immutable byte strings, the selected report field
--  and a declaration span derived from the identified source.
package Spelling with SPARK_Mode, Always_Terminates is
   type Span is record
      First, Count : Natural;
   end record;

   type Declaration is record
      Owner : Natural;
      Name  : Span;
   end record;

   Max_Identifier : constant Positive := 4_096;
   Prefix         : constant String := """Main.";

   function Fits (Part : Span; Size : Natural) return Boolean is
     (Part.First in 1 .. Size and then Part.Count > 0
      and then Part.Count - 1 <= Size - Part.First)
     with Global => null;

   function Fold (C : Character) return Character is
     (if C in 'A' .. 'Z' then Character'Val (Character'Pos (C) + 32) else C)
     with Global => null;

   function Ready
     (Source_Size, Text_Size : Natural; Owner : Positive;
      Item : Declaration; Field : Span) return Boolean is
     (Item.Owner = Owner and then Fits (Item.Name, Source_Size)
      and then Item.Name.Count <= Max_Identifier
      and then Fits (Field, Text_Size)
      and then Field.Count = (Prefix'Length + Item.Name.Count) + 1)
     with Global => null;

   --  Pointwise model of the quoted token. No allocation of a joined name.
   function Spells
     (Source, Text : String; Owner : Positive;
      Item : Declaration; Field : Span) return Boolean is
     (Ready (Source'Length, Text'Length, Owner, Item, Field)
      and then Text (Field.First + (Field.Count - 1)) = '"'
      and then (for all J in 0 .. Prefix'Length - 1 =>
        Fold (Text (Field.First + J)) = Fold (Prefix (J + 1)))
      and then (for all J in 0 .. Item.Name.Count - 1 =>
        Fold (Text (Field.First + (Prefix'Length + J))) =
        Fold (Source (Item.Name.First + J))))
     with Ghost => Static, Global => null,
       Pre => Source'First = 1 and Text'First = 1;

   function Matches
     (Source, Text : String; Owner : Positive;
      Item : Declaration; Field : Span) return Boolean
     with Global => null,
       Pre => Source'First = 1 and Text'First = 1,
       Post => (Static => Matches'Result = Spells (Source, Text, Owner, Item, Field));
end Spelling;
