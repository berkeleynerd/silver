with Ada.Text_IO;

package Console with SPARK_Mode => On is
   --  Status 0 returns up to 16 raw bytes before LF, including any CR or NUL.
   --  Status 1 discards an overlong line through LF or EOF. Status 2 is EOF
   --  before any bytes, 3 is a read error, 4 exhausts 64 reads without LF or
   --  EOF, and 5 is EOF after an unterminated 1 .. 16 bytes. Stop on 2 .. 5.
   --  Each read can block. Only status 0 returns a payload.
   procedure Read_Line (Line : out String; N : out Integer; Status : out Integer)
     with Global => (In_Out => Ada.Text_IO.File_System),
          Always_Terminates => False,
          Pre => Line'First = 1 and then Line'Length = 16,
          Post => Status in 0 .. 5
            and then N in 0 .. 16
            and then (if Status /= 0 then N = 0)
            and then (for all J in N + 1 .. Line'Last => Line (J) = ' ');
end Console;
