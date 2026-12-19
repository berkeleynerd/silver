with Silver_IO.Input;
procedure Main is
   pragma SPARK_Mode (On);
   Line : String := "                                                                ";
   N : Integer := 0;
   Status : Integer := 0;
   Active : Boolean := True;
   North : Boolean := False;
   Has_Key : Boolean := False;
   Unlocked : Boolean := False;
begin
   Silver_IO.Put_Line ("Lantern Tower | Reach the beacon in 24 turns.");
   Silver_IO.Put_Line ("Hall. A brass key glints by the north door. Type help for commands.");
   for Turn in 1 .. 24 loop
      if Active then
         Silver_IO.Input.Read_Line (Line, N, Status);
         if Status = 1 then
            Silver_IO.Put_Line ("Too long. Try up to 64 characters.");
         elsif Status = 6 then
            Silver_IO.Put_Line ("Use printable ASCII.");
         elsif Status /= 0 then
            Active := False;
            if Status = 3 then
               Silver_IO.Put_Line ("Read error.");
            elsif Status = 4 then
               Silver_IO.Put_Line ("Lost the line boundary.");
            elsif Status = 5 then
               Silver_IO.Put_Line ("Incomplete command.");
            end if;
         elsif N = 4 and then Line (1 .. 4) = "help" then
            Silver_IO.Put_Line ("look | take key | inventory | unlock | go north | go south | quit");
         elsif N = 4 and then Line (1 .. 4) = "quit" then
            Active := False;
            Silver_IO.Put_Line ("Farewell.");
         elsif N = 4 and then Line (1 .. 4) = "look" then
            if North then
               Silver_IO.Put_Line ("Tower. The harbor shines below. Stairs lead south.");
            elsif Has_Key then
               Silver_IO.Put_Line ("Hall. The tower lies north.");
            else
               Silver_IO.Put_Line ("Hall. A brass key lies by the north door.");
            end if;
         elsif N = 8 and then Line (1 .. 8) = "go north" then
            if North then
               Silver_IO.Put_Line ("Only sky that way.");
            elsif not Unlocked then
               Silver_IO.Put_Line ("The north door is locked.");
            else
               North := True;
               Silver_IO.Put_Line ("Tower. You light the beacon. The fleet is safe!");
            end if;
         elsif N = 8 and then Line (1 .. 8) = "go south" then
            if North then
               North := False;
               Silver_IO.Put_Line ("Back in the Hall.");
            else
               Silver_IO.Put_Line ("A stone wall blocks your path.");
            end if;
         elsif N = 9 and then Line (1 .. 9) = "inventory" then
            if Has_Key then
               Silver_IO.Put_Line ("Brass key.");
            else
               Silver_IO.Put_Line ("Empty.");
            end if;
         elsif N = 8 and then Line (1 .. 8) = "take key" then
            if North or else Has_Key then
               Silver_IO.Put_Line ("No key here.");
            else
               Has_Key := True;
               Silver_IO.Put_Line ("Taken.");
            end if;
         elsif N = 6 and then Line (1 .. 6) = "unlock" then
            if Unlocked then
               Silver_IO.Put_Line ("Already open.");
            elsif Has_Key then
               Unlocked := True;
               Silver_IO.Put_Line ("The lock clicks open.");
            else
               Silver_IO.Put_Line ("You need a key.");
            end if;
         else
            Silver_IO.Put_Line ("Unknown command. Type help.");
         end if;
      end if;
   end loop;
   if Active then
      Silver_IO.Put_Line ("Night falls. Your 24 turns are up.");
   end if;
end Main;
