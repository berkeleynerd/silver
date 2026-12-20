--  Isolated grammar for one Main, one local and one in-out scalar.
--  Positions in the original are one-based. Internal cursors count bytes
--  consumed, so consuming the last byte never needs a sentinel index.
with Spelling; use Spelling;

package Defining with SPARK_Mode, Always_Terminates is
   type Template is (Update_X, Update_Sum, Step_X, Step_Sum);
   subtype Slot is Positive range 1 .. 66;
   Procedure_Slot : constant Slot := 23;
   Formal_Slot    : constant Slot := 25;

   function Word (Kind : Template; I : Slot) return String
     with Global => null,
       Post => Word'Result'First = 1 and Word'Result'Length in 1 .. 10;

   function Space (C : Character) return Boolean is
     (C in ' ' | ASCII.HT | ASCII.CR | ASCII.LF);

   function Allowed (S : String) return Boolean is
     (for all C of S => C in ' ' .. '~' or else Space (C));

   function Part (C : Character) return Boolean is
     (C in 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_');

   function Pair (S : String; Used : Natural) return Boolean is
     (S'Length - Used >= 2 and then S (Used + 1) = '-' and then S (Used + 2) = '-')
     with Pre => S'First = 1 and Used <= S'Length;

   --  At a comment terminator, consume the CR or LF as whitespace.
   function Trivia (S : String; Used : Natural; Comment : Boolean := False)
                    return Natural
     with Ghost => Static, Global => null,
       Pre => S'First = 1 and Used <= S'Length,
       Post => Trivia'Result in Used .. S'Length,
       Subprogram_Variant => (Decreases => S'Length - Used);

   function Trivia (S : String; Used : Natural; Comment : Boolean := False)
                    return Natural is
     (if Used = S'Length then Used
      elsif Comment then Trivia (S, Used + 1, S (Used + 1) not in ASCII.CR | ASCII.LF)
      elsif Space (S (Used + 1)) then Trivia (S, Used + 1)
      elsif Pair (S, Used) then Trivia (S, Used + 2, True)
      else Used);

   function Token (S : String; Used : Natural; W : String) return Boolean is
     (W'Length <= S'Length - Used
      and then (for all J in W'Range => Fold (S (Used + J)) = W (J))
      and then (not Part (W (1)) or else Used + W'Length = S'Length
                or else not Part (S ((Used + W'Length) + 1))))
     with Pre => S'First = 1 and Used <= S'Length and W'First = 1 and W'Length > 0;

   type Scan_State is record
      Valid : Boolean;
      Used  : Natural;
      Routine, Parameter : Span;
   end record;
   Start : constant Scan_State := (True, 0, (0, 0), (0, 0));
   Failed : constant Scan_State := (False, 0, (0, 0), (0, 0));

   --  Capture only the declaration slots. Later occurrences must match
   --  the same template, but cannot change either saved position.
   function Take (S : String; Before : Scan_State; Pos : Natural;
                  I : Slot; W : String) return Scan_State is
     (if Before.Valid and then Token (S, Pos, W) then
        (True, Pos + W'Length,
         (if I = Procedure_Slot then (Pos + 1, W'Length) else Before.Routine),
         (if I = Formal_Slot then (Pos + 1, W'Length) else Before.Parameter))
      else Failed)
     with Pre => S'First = 1 and Pos <= S'Length and W'First = 1 and W'Length > 0,
       Post => Take'Result.Used <= S'Length;

   --  The first N grammar tokens starting from byte one.
   subtype Depth is Natural range 0 .. Slot'Last;
   function Prefix_Of (S : String; Kind : Template; N : Depth) return Scan_State
     with Ghost => Static, Global => null, Pre => S'First = 1,
       Post => Prefix_Of'Result.Used <= S'Length,
       Subprogram_Variant => (Decreases => N);

   function Prefix_Of (S : String; Kind : Template; N : Depth) return Scan_State is
     (if N = 0 then Start else
        (declare P : constant Scan_State := Prefix_Of (S, Kind, N - 1);
         begin Take (S, P, Trivia (S, P.Used), N, Word (Kind, N))));

   --  Each success has exactly one procedure belonging to Main and
   --  one formal belonging to that procedure. Indices are local ordinals.
   type Unit_Name is (Main);
   type Parameter_Mode is (Input_Output);
   subtype Ordinal is Positive range 1 .. 1;
   type Metadata (Found : Boolean := False) is record
      case Found is
         when False => null;
         when True =>
            Unit_Owner : Unit_Name;
            Procedure_Order, Formal_Owner, Formal_Order : Ordinal;
            Mode : Parameter_Mode;
            Routine, Parameter : Span;
      end case;
   end record;
   Missing : constant Metadata := (Found => False);

   function Finish (P : Scan_State; End_Pos, Size : Natural) return Metadata is
     (if P.Valid and then End_Pos = Size
        and then Fits (P.Routine, Size) and then Fits (P.Parameter, Size)
      then (True, Main, 1, 1, 1, Input_Output, P.Routine, P.Parameter)
      else Missing);

   function Model (S : String; Kind : Template) return Metadata is
     (declare P : constant Scan_State := Prefix_Of (S, Kind, Slot'Last);
      begin Finish (P, Trivia (S, P.Used), S'Length))
     with Ghost => Static, Pre => S'First = 1;

   function Expected (S : String) return Metadata is
     (if not Allowed (S) then Missing
      elsif Model (S, Update_X).Found then Model (S, Update_X)
      elsif Model (S, Update_Sum).Found then Model (S, Update_Sum)
      elsif Model (S, Step_X).Found then Model (S, Step_X)
      else Model (S, Step_Sum))
     with Ghost => Static, Pre => S'First = 1;

   function Read (S : String) return Metadata
     with Global => null, Pre => S'First = 1,
       Post => (Static => Read'Result = Expected (S));

   --  The caller retains the exact input of the report-producing run.
   --  No caller-selected source offset or persisted view crosses this API.
   function Bound_Match (Original, Current, Text : String; Tag : Positive;
                         Field : Span) return Boolean
     with Global => null,
       Pre => Original'First = 1 and Current'First = 1 and Text'First = 1,
       Post => (Static => Bound_Match'Result =
         (Original = Current and then Expected (Current).Found
          and then Spells (Current, Text, Tag, (Tag, Expected (Current).Routine), Field)));
end Defining;
