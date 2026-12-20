with Ada.Numerics.Big_Numbers.Big_Integers;
use Ada.Numerics.Big_Numbers.Big_Integers;
with Positions; use Positions;
with Windows; use Windows;

procedure Exercise with SPARK_Mode, Global => null, Always_Terminates is
   --  The references are original slices at these same two cut points.
   procedure Compare
     (P : in out Position; Left, Right, Saved_Left, Saved_Right : String;
      Finish : Event; Equal : out Boolean)
     with Global => null,
       Pre => Left'Length in 1 .. Width and Right'Length in 1 .. Width
         and Finish /= Data,
       Post => (Runtime => Equal = (Finish = EOF and Left = Saved_Left
                                     and Right = Saved_Right),
                Static => Index (P) = Index (P)'Old
                  + To_Big_Integer (Left'Length + Right'Length))
   is
      W     : Window;
      Echo  : Buffer;
      Count : Size;
   begin
      Feed (W, P, Data, Left, Echo, Count);
      Equal := Echo (1 .. Count) = Saved_Left;
      Feed (W, P, Data, Right, Echo, Count);
      Equal := Equal and Echo (1 .. Count) = Saved_Right;
      Refill (W, Finish, "");
      Equal := Equal and W.Status = Ended;
   end Compare;

   procedure Check_Stop (What : Event; Chunk : String; Expected : State)
     with Global => null,
       Pre => Expected /= Reading and After (Reading, What, Chunk) = Expected
   is
      W     : Window;
      P     : Position;
      Echo  : Buffer;
      Count : Size;
   begin
      Feed (W, P, What, Chunk, Echo, Count);
      pragma Assert (W.Status = Expected and Count = 0);
      Feed (W, P, Data, "suffix", Echo, Count);
      pragma Assert (W.Status = Expected and Count = 0);
      pragma Assert (Static => Index (P) = 0);
      Reset (P);
   end Check_Stop;

   P     : Position;
   W     : Window;
   Echo  : Buffer;
   Count : Size;
   Equal : Boolean;
   Edge  : constant String (Positive'Last - 1 .. Positive'Last) := "nu";
begin
   --  A short read straddles a logical block. Include both byte extremes.
   Feed (W, P, Data, "1234567", Echo, Count);
   pragma Assert (Count = 7 and P.Within = 7 and P.Block = 0);
   Feed (W, P, Data, Character'First & Character'Last, Echo, Count);
   pragma Assert (Count = 2 and P.Within = 1 and P.Block = 1);
   pragma Assert (Echo (1) = Character'First and Echo (2) = Character'Last);
   Reset (P);

   --  Check the carry itself before moving beyond it.
   P.Block := Block_Number'Last;
   P.Within := Offset'Last;
   Feed (W, P, Data, "!", Echo, Count);
   pragma Assert (Count = 1 and Echo (1) = '!');
   pragma Assert (P.Groups /= null and P.Block = 0 and P.Within = 0);
   pragma Assert (Static => Index (P) = 2_147_483_648);
   Reset (P);

   --  A token split exactly at 2**31. Seed the counter, no giant input.
   P.Block := Block_Number'Last;
   P.Within := 6;
   Compare (P, Edge, "ll;--end", "nu", "ll;--end", EOF, Equal);
   pragma Assert (Equal);
   pragma Assert (P.Groups /= null and P.Block = 1 and P.Within = 0);
   pragma Assert (Static => Index (P) = 2_147_483_656);
   Reset (P);

   Compare (P, "nu", "lX;--end", "nu", "ll;--end", EOF, Equal);
   pragma Assert (not Equal);
   Compare (P, "nu", "ll;--end", "nu", "ll;--end", Fault, Equal);
   pragma Assert (not Equal);
   Reset (P);
   Check_Stop (EOF, "", Ended);
   Check_Stop (Fault, "", Failed);
   Check_Stop (Data, "", Failed);
   Check_Stop (Data, "123456789", Failed);
   Check_Stop (EOF, "x", Failed);
   Check_Stop (Fault, "x", Failed);
end Exercise;
