procedure Main is
   pragma SPARK_Mode (On);
   subtype Wide is Integer range -10 .. 10;
   subtype Narrow is Integer range 0 .. 3;
   function Bad (X : in Wide) return Narrow is (X);
begin
   null;
end Main;
