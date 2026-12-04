procedure Main is
   pragma SPARK_Mode (On);
   subtype Small is Integer range -10 .. 10;
   subtype Positive_Small is Integer range 1 .. 10;
   subtype Modulus_Result is Integer range 0 .. 3;
   subtype Sum_Result is Integer range -20 .. 20;
   function Ordinary (X : in Small) return Modulus_Result is
   begin return X mod 4; end Ordinary;
   function Expression (X : in Small) return Modulus_Result is (X mod 4);
   function Divide (X : in Positive_Small) return Small is (10 / X);
   function Guarded (X : in Small) return Boolean is
     (X > 0 and then Divide (X) > 0);
   function Unused (X : in Small) return Modulus_Result is (X mod 4);
   function Mix (A : in Small; B : in Small) return Sum_Result is (A + B);
   Total : Sum_Result := 0;
   R : Modulus_Result := Expression (X => Expression (X => 4));
   Flag : Boolean := Guarded (1);
begin
   R := Ordinary (-9);
   R := Expression (-9);
   R := Expression (X => Expression (X => 4));
   Flag := Guarded (-1);
   Total := Mix (B => Expression (3), A => Expression (2));
end Main;
