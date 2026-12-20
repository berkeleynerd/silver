with Ada.Numerics.Big_Numbers.Big_Integers;
use Ada.Numerics.Big_Numbers.Big_Integers;
with Positions; use Positions;

package Windows with SPARK_Mode, Always_Terminates is
   subtype Size is Natural range 0 .. Width;
   subtype Buffer is String (1 .. Width);
   type Event is (Data, EOF, Fault);
   type State is (Reading, Ended, Failed);
   type Window is record
      Bytes  : Buffer := (others => Character'First);
      Filled : Size := 0;
      Used   : Size := 0;
      Status : State := Reading;
   end record;

   function After (Before : State; What : Event; Chunk : String)
                   return State is
     (if Before /= Reading then Before
      elsif What = Data and Chunk'Length in 1 .. Width then Reading
      elsif What = EOF and Chunk'Length = 0 then Ended
      else Failed)
     with Global => null;

   procedure Refill (W : in out Window; What : Event; Chunk : String)
     with Global => null,
       Pre => W.Used = W.Filled,
       Post => W.Status = After (W.Status'Old, What, Chunk)
         and then W.Used = 0
         and then (if W.Status = Reading then
                     W.Filled in 1 .. Width and then W.Filled = Chunk'Length
                     and then W.Bytes (1 .. W.Filled) = Chunk
                   else W.Filled = 0);

   procedure Take (W : in out Window; P : in out Position; Item : out Character)
     with Global => null,
       Pre => W.Status = Reading and W.Used < W.Filled,
       Post => (Runtime => W.Used = W.Used'Old + 1
                  and then W.Filled = W.Filled'Old
                  and then W.Bytes = W.Bytes'Old and then W.Status = Reading
                  and then Item = W.Bytes (W.Used),
                Static => Index (P) = Index (P)'Old + 1);

   --  Checked caller for any initial position and any single read outcome.
   --  Only the prefix of Echo of length Count is output data.
   procedure Feed
     (W : in out Window; P : in out Position; What : Event; Chunk : String;
      Echo : out Buffer; Count : out Size)
     with Global => null,
       Pre => W.Used = W.Filled,
       Post => (Runtime => W.Status = After (W.Status'Old, What, Chunk)
                  and then W.Used = W.Filled and then W.Used = Count
                  and then (if W.Status = Reading then
                              Count in 1 .. Width and then Count = Chunk'Length
                              and then Echo (1 .. Count) = Chunk
                            else Count = 0),
                Static => Index (P) = Index (P)'Old + To_Big_Integer (Count));
end Windows;
