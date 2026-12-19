with Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Line : String := "                ";
   N : Integer := 0;
   Status : Integer := 0;
   Active : Boolean := True;
   North : Boolean := False;
begin
   for Turn in 1 .. 16 loop
      if Active then
         -- Script
         Status := 0;
         if Turn = 1 or else Turn = 3 or else Turn = 6 then
            Line := "look            ";
            N := 4;
         elsif Turn = 2 then
            Line := "go north        ";
            N := 8;
         elsif Turn = 4 then
            Line := "jump            ";
            N := 4;
         elsif Turn = 5 then
            Status := 1;
         else
            Status := 2;
         end if;
         -- Dispatch
         if Status = 1 then
            Silver_IO.Put_Line ("Too long");
         elsif Status /= 0 then
            Active := False;
            if Status = 3 then
               Silver_IO.Put_Line ("Read error");
            elsif Status = 4 then
               Silver_IO.Put_Line ("Input limit");
            elsif Status = 5 then
               Silver_IO.Put_Line ("Incomplete");
            end if;
         elsif N = 4 and then Line (1 .. 4) = "look" then
            if North then
               Silver_IO.Put_Line ("Tower");
            else
               Silver_IO.Put_Line ("Hall");
            end if;
         elsif N = 8 and then Line (1 .. 8) = "go north" then
            if North then
               Silver_IO.Put_Line ("No exit");
            else
               North := True;
               Silver_IO.Put_Line ("Moved");
            end if;
         elsif N = 8 and then Line (1 .. 8) = "go south" then
            if North then
               North := False;
               Silver_IO.Put_Line ("Moved");
            else
               Silver_IO.Put_Line ("No exit");
            end if;
         else
            Silver_IO.Put_Line ("Unknown");
         end if;
      end if;
   end loop;
end Main;
