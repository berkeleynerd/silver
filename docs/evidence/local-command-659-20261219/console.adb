with Ada.Text_IO;
with Interfaces.C;

package body Console with SPARK_Mode => On is
   use type Interfaces.C.long;
   use type Interfaces.C.size_t;
   use type Interfaces.C.unsigned_char;

   --  Linux LP64 libc read(2). The C ABI passes this in out scalar by
   --  pointer. Use descriptor 0 exclusively, without buffered stdin reads.
   function Read_Byte
     (Descriptor : Interfaces.C.int;
      Item       : in out Interfaces.C.unsigned_char;
      Count      : Interfaces.C.size_t) return Interfaces.C.long
     with Import, Convention => C, External_Name => "read",
          Side_Effects, Always_Terminates => False,
          Global => (In_Out => Ada.Text_IO.File_System),
          Pre => Count = 1;

   procedure Read_Line (Line : out String; N : out Integer; Status : out Integer)
   is
      Buffer : String (1 .. 16) := (others => ' ');
      Byte   : Interfaces.C.unsigned_char := 0;
      Got    : Interfaces.C.long;
   begin
      Status := 4;
      for I in 1 .. 64 loop
         pragma Loop_Invariant (Status = 4);
         pragma Loop_Invariant
           (for all J in I .. Buffer'Last => Buffer (J) = ' ');
         Got := Read_Byte (0, Byte, 1);
         if Got = 0 then
            Status := (if I = 1 then 2 elsif I - 1 > Buffer'Last then 1 else 5);
            exit;
         elsif Got /= 1 then
            Status := 3;
            exit;
         elsif Byte = 10 then
            if I - 1 > Buffer'Last then
               Status := 1;
               exit;
            end if;
            Line := Buffer;
            N := I - 1;
            Status := 0;
            return;
         elsif I <= Buffer'Last then
            Buffer (I) := Character'Val (Byte);
         end if;
      end loop;
      Line := (others => ' ');
      N := 0;
   end Read_Line;
end Console;
