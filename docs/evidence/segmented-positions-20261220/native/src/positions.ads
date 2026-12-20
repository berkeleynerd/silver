with Ada.Numerics.Big_Numbers.Big_Integers;
use Ada.Numerics.Big_Numbers.Big_Integers;

package Positions with SPARK_Mode, Always_Terminates is
   Width : constant := 8;
   subtype Offset is Natural range 0 .. Width - 1;
   subtype Block_Number is Natural range 0 .. 2 ** 28 - 1;

   --  One cell per completed group of 2**28 blocks. No total in a scalar.
   type Cell;
   type Chain is access Cell;
   type Cell is record
      Previous : Chain;
   end record;
   type Position is record
      Groups : Chain;
      Block  : Block_Number := 0;
      Within : Offset := 0;
   end record;

   function Depth (List : access constant Cell) return Big_Natural
     with Ghost => Static, Global => null,
       Subprogram_Variant => (Structural => List);
   function Depth (List : access constant Cell) return Big_Natural is
     (if List = null then 0 else 1 + Depth (List.Previous));

   function Ordinal (P : Position) return Big_Natural is
     (Depth (P.Groups) * (To_Big_Integer (Block_Number'Last) + 1)
        + To_Big_Integer (P.Block))
     with Ghost => Static, Global => null;

   function Index (P : Position) return Big_Natural is
     (Ordinal (P) * To_Big_Integer (Width) + To_Big_Integer (P.Within))
     with Ghost => Static, Global => null;

   procedure Advance (P : in out Position)
     with Global => null,
       Post => (Runtime => P.Within = (P.Within'Old + 1) mod Width,
                Static => Index (P) = Index (P)'Old + 1
                  and Ordinal (P) = Ordinal (P)'Old
                    + To_Big_Integer (if P.Within'Old = Offset'Last then 1 else 0));

   procedure Reset (P : in out Position)
     with Global => null,
       Post => (Runtime => P.Groups = null and P.Block = 0 and P.Within = 0,
                Static => Index (P) = 0);
end Positions;
