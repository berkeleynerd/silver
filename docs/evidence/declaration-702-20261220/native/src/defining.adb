package body Defining with SPARK_Mode is
   function Word (Kind : Template; I : Slot) return String is
     (case I is
         when 1 => "with",
         when 2 => "silver_io",
         when 3 | 12 | 21 | 45 | 48 | 51 | 57 | 63 | 66 => ";",
         when 4 | 22 => "procedure",
         when 5 | 65 => "main",
         when 6 | 15 | 31 => "is",
         when 7 => "pragma",
         when 8 => "spark_mode",
         when 9 | 24 | 40 | 60 => "(",
         when 10 => "on",
         when 11 | 30 | 44 | 62 => ")",
         when 13 => "subtype",
         when 14 | 29 | 54 => "small",
         when 16 => "integer",
         when 17 => "range",
         when 18 => "0",
         when 19 => "..",
         when 20 | 36 => "9",
         when Procedure_Slot | 50 | 59 =>
            (if Kind in Update_X | Update_Sum then "update" else "step"),
         when Formal_Slot | 34 | 38 | 41 =>
            (if Kind in Update_X | Step_X then "x" else "sum"),
         when 26 | 53 => ":",
         when 27 => "in",
         when 28 => "out",
         when 32 | 58 => "begin",
         when 33 | 47 => "if",
         when 35 => "<",
         when 37 => "then",
         when 39 | 55 => ":=",
         when 42 => "+",
         when 43 | 56 => "1",
         when 46 | 49 | 64 => "end",
         when 52 | 61 => "value");

   function Skip (S : String; Used : Natural) return Natural
     with Global => null, Pre => S'First = 1 and Used <= S'Length,
       Post => (Runtime => Skip'Result in Used .. S'Length,
                Static => Skip'Result = Trivia (S, Used));

   function Skip (S : String; Used : Natural) return Natural is
      Pos : Natural := Used;
      Comment : Boolean := False;
   begin
      while Pos < S'Length loop
         pragma Loop_Invariant (Pos in Used .. S'Length);
         pragma Loop_Invariant (Static => Trivia (S, Used) = Trivia (S, Pos, Comment));
         pragma Loop_Variant (Increases => Pos);
         if Comment then
            Pos := Pos + 1;
            Comment := S (Pos) not in ASCII.CR | ASCII.LF;
         elsif Space (S (Pos + 1)) then
            Pos := Pos + 1;
         elsif Pair (S, Pos) then
            Pos := Pos + 2;
            Comment := True;
         else
            exit;
         end if;
      end loop;
      return Pos;
   end Skip;

   function Scan (S : String; Kind : Template) return Metadata
     with Global => null, Pre => S'First = 1,
       Post => (Static => Scan'Result = Model (S, Kind));

   function Scan (S : String; Kind : Template) return Metadata is
      P : Scan_State := Start;
   begin
      for I in Slot loop
         --  Failed is absorbing. Avoid traversing leading trivia again.
         if P.Valid then
            P := Take (S, P, Skip (S, P.Used), I, Word (Kind, I));
         end if;
         pragma Loop_Invariant (P.Used <= S'Length);
         pragma Loop_Invariant (Static => P = Prefix_Of (S, Kind, I));
      end loop;
      return Finish (P, Skip (S, P.Used), S'Length);
   end Scan;

   function Read (S : String) return Metadata is
      Result : Metadata;
   begin
      if not Allowed (S) then
         return Missing;
      end if;
      Result := Scan (S, Update_X);
      if not Result.Found then
         Result := Scan (S, Update_Sum);
      end if;
      if not Result.Found then
         Result := Scan (S, Step_X);
      end if;
      if not Result.Found then
         Result := Scan (S, Step_Sum);
      end if;
      return Result;
   end Read;

   function Bound_Match (Original, Current, Text : String; Tag : Positive;
                         Field : Span) return Boolean is
      --  Use the proved Read and Matches contracts at this call site.
      pragma Annotate (GNATprove, Hide_Info, "Expression_Function_Body", Spells);
      pragma Annotate (GNATprove, Hide_Info, "Expression_Function_Body", Expected);
   begin
      if Original /= Current then
         return False;
      end if;
      declare
         Item : constant Metadata := Read (Current);
      begin
         return Item.Found
           and then Matches (Current, Text, Tag, (Tag, Item.Routine), Field);
      end;
   end Bound_Match;
end Defining;
