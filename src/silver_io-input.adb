with Interfaces.C;
with Silver_Input_Libc;
with Silver_Output_Libc;

package body Silver_IO.Input with SPARK_Mode => On is
   use type Interfaces.C.long;
   use type Interfaces.C.unsigned_char;

   procedure Read_Line (Line : out Line_Buffer; N, Status : out Integer) is
      Item : Interfaces.C.unsigned_char := 0;
      Got : Interfaces.C.long;
      Invalid : Boolean := False;
   begin
      Line := (others => ' ');
      N := 0;
      Stop := No_Read;
      Used := 0;
      Bytes := (others => ' ');
      case State is
         when Ended => Status := 2; return;
         when Failed => Status := 3; return;
         when Lost => Status := 4; return;
         when Ready => null;
      end case;

      for I in 1 .. Attempts loop
         pragma Loop_Invariant (Static => Used = I - 1);
         pragma Loop_Invariant (Static =>
           (for all J in 1 .. Used => Bytes (J) /= Character'Val (10)));
         pragma Loop_Invariant (Static =>
           Invalid = (for some J in 1 .. Used =>
             Character'Pos (Bytes (J)) not in 32 .. 126));
         pragma Loop_Invariant (Static =>
           (for all J in Line'Range =>
             (if J >= I then Line (J) = ' ' else Line (J) = Bytes (J))));
         Got := Silver_Input_Libc.Read_Byte (0, Item, 1);
         if Got = 0 then
            Stop := End_Of_Input;
            State := Ended;
            Status := (if I = 1 then 2 elsif I > Capacity + 1 then 1 else 5);
            Line := (others => ' ');
            return;
         elsif Got /= 1 then
            Stop := Read_Error;
            State := Failed;
            Status := 3;
            Line := (others => ' ');
            Silver_Output_Libc.Set_Exit_Status (1);
            return;
         elsif Item = 10 then
            Stop := Delimiter;
            if I > Capacity + 1 then
               Status := 1;
               Line := (others => ' ');
            elsif Invalid then
               Status := 6;
               Line := (others => ' ');
            else
               Status := 0;
               N := I - 1;
            end if;
            return;
         end if;
         Used := I;
         Bytes (I) := Character'Val (Item);
         if I <= Capacity then
            Line (I) := Character'Val (Item);
         end if;
         if Item not in 32 .. 126 then
            Invalid := True;
         end if;
      end loop;
      Stop := Exhausted;
      State := Lost;
      Status := 4;
      Line := (others => ' ');
      Silver_Output_Libc.Set_Exit_Status (1);
   end Read_Line;
end Silver_IO.Input;
