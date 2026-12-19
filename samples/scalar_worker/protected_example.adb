package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Gate is
      procedure Offer is
      begin
         if not Pending then
            if Code = 101 then
               Code := 102;
            else
               Code := 101;
            end if;
            Pending := True;
         end if;
      end Offer;
      entry Take (Command : out Integer) when Pending is
      begin
         Command := Code;
         Pending := False;
      end Take;
      procedure Claim (Player : in Integer) is
      begin
         if Owner = 0 and then Player >= 1 and then Player <= 2 then
            Owner := Player;
         end if;
      end Claim;
   end Gate;
   function Decode (Command : in Integer) return Integer is
      Result : Integer := 0;
   begin
      if Command = 101 then
         Result := 1;
      elsif Command = 102 then
         Result := 2;
      end if;
      return Result;
   end Decode;
   task body Feeder is
   begin
      loop
         Gate.Offer;
      end loop;
   end Feeder;
   task body Worker is
      Request : Integer;
      Candidate : Integer;
   begin
      loop
         Gate.Take (Request);
         Candidate := Decode (Request);
         Gate.Claim (Candidate);
      end loop;
   end Worker;
end Protected_Example;
