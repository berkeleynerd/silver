pragma SPARK_Mode (On);
procedure Main is
   subtype Small is Integer range -10 .. 10;
   subtype Nonzero is Integer range 1 .. 10;
   function Add_Chain (A : in Small; B : in Small; C : in Small) return Integer is
   begin return A + B - C; end Add_Chain;
   function Mul_Chain (A : in Small; B : in Nonzero; C : in Nonzero) return Integer is
   begin return A * B / C; end Mul_Chain;
   function Div_Chain (A : in Small; B : in Nonzero; C : in Nonzero) return Integer is
   begin return A / B mod C; end Div_Chain;
   function Rem_Chain (A : in Small; B : in Nonzero; C : in Nonzero) return Integer is
   begin return A rem B * C; end Rem_Chain;
   function Mixed (A : in Small; B : in Small; C : in Small) return Integer is
   begin return A + B * C; end Mixed;
   function Grouped (A : in Small; B : in Small; C : in Small) return Integer is
   begin return (A + B) - C; end Grouped;
   function Signed (A : in Small; B : in Nonzero) return Integer is
   begin return -A mod B; end Signed;
   function Absolute (A : in Small; B : in Nonzero) return Integer is
   begin return abs A * B; end Absolute;
   R : Integer := 0;
begin
   R := Add_Chain (2, 3, 4);
   R := Mul_Chain (2, 3, 4);
   R := Div_Chain (9, 2, 3);
   R := Rem_Chain (9, 2, 3);
   R := Mixed (2, 3, 4);
   R := Grouped (2, 3, 4);
   R := Signed (3, 2);
   R := Absolute (-3, 2);
end Main;
