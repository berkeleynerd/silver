with Ada.Text_IO;

package Silver_IO.Input with SPARK_Mode => On is
   Capacity : constant Positive := 64;
   Attempts : constant Positive := Capacity + 48;
   subtype Line_Buffer is String (1 .. Capacity);

   --  The application can call Read_Line but cannot access the stream
   --  state. A terminal stream never consults the descriptor again.
   type Stream_State is (Ready, Ended, Failed, Lost);
   State : Stream_State := Ready;

   --  Ghost observations record the non-LF bytes returned by libc and
   --  why this call ended. The unused suffix carries no evidence.
   type Stop_Kind is (No_Read, Delimiter, End_Of_Input, Read_Error, Exhausted);
   Stop : Stop_Kind := No_Read with Ghost => Static;
   Bytes : String (1 .. Attempts) := (others => ' ') with Ghost => Static;
   Used : Natural range 0 .. Attempts := 0 with Ghost => Static;

   --  Status 0 succeeds, 1 rejects excess data, 2 signals EOF, 3 signals
   --  an external error, 4 loses framing, 5 rejects an incomplete final
   --  line, 6 rejects a nonprintable byte. 3 and 4 set failure exit status.
   procedure Read_Line (Line : out Line_Buffer; N, Status : out Integer)
     with Global => (In_Out => (Ada.Text_IO.File_System, State),
                     Output => (Stop, Bytes, Used)),
          Always_Terminates => False,
          Post => (Static =>
            N in 0 .. Capacity and then Status in 0 .. 6
            and then (for all J in Line'Range =>
              Character'Pos (Line (J)) in 32 .. 126
              and then (if J > N then Line (J) = ' '))
            and then (if Status /= 0 then N = 0)
            and then (if Status = 0 then N = Used
              and then Line (1 .. N) = Bytes (1 .. Used))
            and then (for all J in 1 .. Used => Bytes (J) /= Character'Val (10))
            and then (if State'Old /= Ready then
              Stop = No_Read and then Used = 0 and then State = State'Old
              and then Status = (case State'Old is
                when Ended => 2, when Failed => 3, when Lost => 4, when Ready => 0)
            else
              (case Stop is
                 when No_Read => False,
                 when Delimiter =>
                   State = Ready and then Used < Attempts
                   and then Status =
                     (if Used > Capacity then 1
                      elsif (for some I in 1 .. Used =>
                        Character'Pos (Bytes (I)) not in 32 .. 126) then 6
                      else 0),
                 when End_Of_Input =>
                   State = Ended and then Used < Attempts
                   and then Status = (if Used = 0 then 2 elsif Used > Capacity then 1 else 5),
                 when Read_Error => State = Failed and then Status = 3 and then Used < Attempts,
                 when Exhausted => State = Lost and then Status = 4 and then Used = Attempts)));
end Silver_IO.Input;
