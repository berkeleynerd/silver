module

public import Silver.LocalInputSourceLoop
public import Silver.InputProfileSpecSource
public import Silver.InputProfileBodySource
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section
noncomputable section

namespace Silver.LocalInput.Scanner.Native

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def digits (n : Nat) : List Char := (toString n).toList
def quoted (tok : Token) : List Char := '"' :: tok.spelling.toList ++ ['"']
def truth (b : Bool) : List Char := if b then driver_chars% "True" else driver_chars% "False"

def Code.render : Code → List Char
  | .invalid => driver_chars% "Invalid"
  | .buffer => driver_chars% "Buffer_Object"
  | .integer => driver_chars% "Integer_Object"
  | .boolean => driver_chars% "Boolean_Object"
  | .main => driver_chars% "Main_Body"
  | .thenArm => driver_chars% "Then_Arm"
  | .elseArm => driver_chars% "Else_Arm"
  | .loopBody => driver_chars% "Loop_Body"
  | .nextArm => driver_chars% "Next_Arm"
  | .lastArm => driver_chars% "Last_Arm"
  | .closeBlock => driver_chars% "Close_Block"
  | .readCall => driver_chars% "Read_Call"
  | .outputCall => driver_chars% "Output_Call"
  | .basic => driver_chars% "Basic"
  | .finish => driver_chars% "Finish"

/-- Enumeration order is significant in both Ada ranges. -/
def renderCodes (ks : List Code) : List Char :=
  ((ks.take 5).map Code.render |>.intersperse (driver_chars% ", ")).flatten ++
  driver_chars% ",\n      " ++
  (((ks.drop 5).take 6).map Code.render |>.intersperse (driver_chars% ", ")).flatten ++
  driver_chars% ",\n      " ++
  ((ks.drop 11).map Code.render |>.intersperse (driver_chars% ", ")).flatten

def Choice.render : Choice → List Char
  | .single k => k.render
  | .interval l h => l.render ++ driver_chars% " .. " ++ h.render
  | .alternatives x y z =>
    x.render ++ driver_chars% " | " ++ y.render ++ driver_chars% " | " ++ z.render

def markerName : Marker → List Char
  | .main => Code.main.render
  | .thenArm => Code.thenArm.render
  | .elseArm => Code.elseArm.render

def Edit.render : Edit → List Char
  | .reject => driver_chars% " return Bad;\n"
  | .push full => driver_chars% r###"
            if S.Count = Max_Source_Length then return Bad; end if;
            return (S with delta Position => Item.After, Count => S.Count + 1,
                    Frames => (S.Frames with delta S.Count + 1 => Item), Nonempty => "### ++
      truth full ++ driver_chars% ");\n"
  | .advance full => driver_chars% r###"
            return (S with delta Position => Item.After, Nonempty => "### ++
      truth full ++ driver_chars% ");\n"
  | .replace m full => driver_chars% r###"
            if S.Count = 0 then return Bad; end if;
            return (S with delta Position => Item.After, Nonempty => "### ++ truth full ++
      driver_chars% r###",
                    Frames => (S.Frames with delta S.Count => ("### ++ markerName m ++
      driver_chars% ", Item.After, No_Name)));\n"
  | .pop full => driver_chars% r###"
            if S.Count = 0 then return Bad; end if;
            return (S with delta Position => Item.After, Count => S.Count - 1, Nonempty => "### ++
      truth full ++ driver_chars% ");\n"
  | .statement full read output => driver_chars% r###"
            return (S with delta Position => Item.After, Nonempty => "### ++ truth full ++
      driver_chars% r###",
                    Reads => S.Reads or Item.Kind = "### ++ read.render ++ driver_chars% r###",
                    Outputs => S.Outputs or Item.Kind = "### ++ output.render ++ driver_chars% ");\n"
  | .finish done => driver_chars% r###"
            return (S with delta Position => Item.After, Finished => "### ++ truth done ++
      driver_chars% ");\n"

def Case.render (c : Case) : List Char :=
  driver_chars% "         when " ++ c.choice.render ++ driver_chars% " =>" ++ c.edit.render

def Test.render : Test → List Char
  | .position => driver_chars% "S.Position /= 0"
  | .finished => driver_chars% "not S.Finished"

def renderTests (ts : List Test) :=
  ((ts.map Test.render).intersperse (driver_chars% " and then ")).flatten

def renderExcluded (ts : List Token) : List Char :=
  ts.flatMap fun tok =>
    driver_chars% "\n      and then not Is_Word (Text, Name, " ++ quoted tok ++ [')']

/-- One nested Take per entry in the Header plan. Child wraps the
first argument over a line boundary after its first Take. -/
def renderTakes (start : List Char) (ts : List Token) (wrap : Bool := false) : List Char :=
  ts.zipIdx.foldl (fun result pair =>
    driver_chars% "Take (Text, " ++ result ++
      (if wrap && pair.2 == 1 then driver_chars% ",\n          " else driver_chars% ", ") ++
      quoted pair.1 ++ [')']) start

/-- Actual subprogram definitions at the boundary with the executable
lexical library. The index fixes the argument and result types of each
definition. Valid is shared by name checks, lookup and Fresh. -/
inductive Helper : Type → Type
  | bounded : Helper (Text → Bool)
  | next : Helper (Nat → Nat)
  | identifier : Helper (Nat → Span)
  | valid : Helper (Span → Bool)
  | isWord : Helper (Span → Token → Bool)
  | take : Helper (Nat → Token → Nat)
  | number : Helper (Nat → Guarded.DecimalResult)
  | literal : Helper (Nat → Guarded.DecimalResult)

def Helper.eval (c : Library) (t : Source) : {α : Type} → Helper α → α
  | _, .bounded => fun text =>
    decide (text.first = 1 ∧ 1 ≤ text.bytes.length ∧ text.bytes.length ≤ maxSourceLength)
  | _, .next => skip c t
  | _, .identifier => capture c t
  | _, .valid => fun n => decide (n.Valid t)
  | _, .isWord => word c t
  | _, .take => consume c t
  | _, .number => numeric c t
  | _, .literal => sizedLiteral c t

def helpers (c : Library) (t : Source) : Leaves :=
  ⟨Helper.next.eval c t, Helper.identifier.eval c t, Helper.isWord.eval c t,
    Helper.take.eval c t, Helper.number.eval c t, Helper.literal.eval c t,
    equivalent c t, allowed c t⟩

theorem helpers_eq (c : Library) (t : Source) : helpers c t = native c t := rfl

def Helper.render : {α : Type} → Helper α → List Char
  | _, .bounded => driver_chars% r###"   function Bounded (Text : String) return Boolean is
     (Text'First = 1 and then Text'Length in 1 .. Max_Source_Length)
     with Global => null;

   --  All spans are half-open in the one-based source. A zero position
   --  propagates failure, including through nested sequences of tokens.
   type Span is record
      First, After : Literal_Position := 0;
   end record;
   No_Name : constant Span := (0, 0);

"###
  | _, .next => driver_chars% r###"   function Next (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text),
       Post => Next'Result = 0 or else Next'Result in Position .. Text'Last + 1
   is
      P : Cursor;
   begin
      if Position not in 1 .. Text'Last + 1 then return 0; end if;
      P := Position;
      Skip_Trivia (Text, P);
      return P;
   end Next;

"###
  | _, .identifier => driver_chars% r###"   function Identifier (Text : String; Position : Literal_Position) return Span
     with Global => null, Pre => Bounded (Text),
       Post => Identifier'Result = No_Name or else
         (Identifier'Result.First in 1 .. Text'Last
          and then Identifier'Result.After in Identifier'Result.First + 1 .. Text'Last + 1)
   is
      First : constant Literal_Position := Next (Text, Position);
      Last : Cursor;
      Matched : Boolean;
   begin
      if First = 0 then return No_Name; end if;
      Last := First;
      Match_Identifier (Text, Last, Matched);
      return (if Matched then (First, Last) else No_Name);
   end Identifier;

"###
  | _, .valid => driver_chars% r###"   function Valid (Text : String; Name : Span) return Boolean is
     (Name.First > 0 and then Name.First < Name.After and then Name.After <= Text'Last + 1)
     with Global => null, Pre => Bounded (Text);

"###
  | _, .isWord => driver_chars% r###"   function Is_Word (Text : String; Name : Span; Word : String) return Boolean is
     (Valid (Text, Name) and then Name_Is (Text, Name.First, Name.After, Word))
     with Global => null, Pre => Bounded (Text) and then Word'First = 1
       and then Word'Length in 1 .. 16;

   --  Word tokens use whole identifiers. Compound delimiters consume
   --  contiguous bytes, with trivia only before or after the entire token.
"###
  | _, .take => driver_chars% r###"   function Take (Text : String; Position : Literal_Position; Token : String)
      return Literal_Position
     with Global => null, Pre => Bounded (Text) and then Token'First = 1
       and then Token'Length in 1 .. 16
   is
      P : constant Literal_Position := Next (Text, Position);
   begin
      if P = 0 then return 0; end if;
      if Is_Letter (Token (1)) then
         declare
            Name : constant Span := Identifier (Text, P);
         begin
            return (if Is_Word (Text, Name, Token) then Name.After else 0);
         end;
      elsif P + Token'Length <= Text'Last + 1
        and then Text (P .. (P + Token'Length) - 1) = Token
      then return P + Token'Length;
      else return 0;
      end if;
   end Take;

"###
  | _, .number => driver_chars% r###"   function Number (Text : String; Position : Literal_Position) return Decimal_Result
     with Global => null, Pre => Bounded (Text)
   is
      P : constant Literal_Position := Next (Text, Position);
   begin
      return (if P = 0 then Invalid_Decimal else Read_Capacity (Text, P));
   end Number;

"###
  | _, .literal => driver_chars% r###"   function Literal (Text : String; Position : Literal_Position) return Decimal_Result
     with Global => null, Pre => Bounded (Text)
   is
      First : constant Literal_Position := Next (Text, Position);
      Last : Cursor;
      Length : Capacity_Value;
      Matched : Boolean;
   begin
      if First = 0 then return Invalid_Decimal; end if;
      Last := First;
      Match_Sized_Literal (Text, Last, Matched, Length);
      return (if Matched then (Last, Length) else Invalid_Decimal);
   end Literal;

"###

def specification (a : Plan) : List Char :=
  driver_chars% r###"--  Finite sequential Main with direct calls to Silver_IO.Input.Read_Line.
--  An accepted body always contains a syntactic read. Output is optional.
package Silver_Input_Profile with SPARK_Mode => On is
   Buffer_Length : constant Positive := "### ++
    digits a.bufferLength ++
    driver_chars% r###";

   type Analysis_Result is record
      Accepted, Uses_Output : Boolean := False;
   end record;
   Invalid_Analysis : constant Analysis_Result := (others => False);

   function Analyze_Model (Source : String) return Analysis_Result
     with Ghost => Static, Global => null;
   function Is_Member (Source : String) return Boolean is
     (Analyze_Model (Source).Accepted)
     with Ghost => Static, Global => null;

   function Analyze (Source : String) return Analysis_Result
     with Global => null,
       Post => (Static => Analyze'Result = Analyze_Model (Source));
end Silver_Input_Profile;
"###

def implementation (a : Plan) (ks : List Code) (table : List Case) (ts : List Test) : List Char :=
  -- A right-associated join keeps kernel checking linear in the literal regions.
  List.flatten [
    driver_chars% r###"with Silver_Profile;
with Silver_Output_Lexical;

package body Silver_Input_Profile with SPARK_Mode => On is
   use Silver_Profile;
   use Silver_Output_Lexical;

"###,
    Helper.bounded.render,
    Helper.next.render,
    Helper.identifier.render,
    Helper.valid.render,
    Helper.isWord.render,
    Helper.take.render,
    Helper.number.render,
    Helper.literal.render,
    driver_chars% r###"   function Flag (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Name : constant Span := Identifier (Text, Position);
   begin
      return (if Is_Word (Text, Name, "###,
    quoted a.truth,
    driver_chars% r###") or else Is_Word (Text, Name, "###,
    quoted a.falsity,
    driver_chars% r###")
              then Name.After else 0);
   end Flag;

   function Header (Text : String) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Child : constant Literal_Position :=
        "###,
    renderTakes (digits a.first) a.child true,
    driver_chars% r###";
      Main : constant Literal_Position :=
        "###,
    renderTakes (driver_chars% "Child") a.main,
    driver_chars% r###";
      Mode : constant Literal_Position :=
        "###,
    renderTakes (driver_chars% "Main") a.mode,
    driver_chars% r###";
   begin
      return "###,
    renderTakes (driver_chars% "Mode") a.tail,
    driver_chars% r###";
   end Header;

   --  Only declarations and open control constructs occupy stack slots.
   --  Each push consumes source bytes and a loop's name leaves with its
   --  frame. The source bound therefore covers every possible stack depth.
   type Event_Kind is
     ("###,
    renderCodes ks,
    driver_chars% r###");
   type Event is record
      Kind : Event_Kind;
      After : Literal_Position;
      Name : Span;
   end record;
   Failure : constant Event := ("###,
    Code.invalid.render,
    driver_chars% r###", 0, No_Name);
   subtype Depth is Natural range 0 .. Max_Source_Length;
   type Stack is array (Positive range 1 .. Max_Source_Length) of Event;
   type State is record
      Position : Literal_Position;
      Count : Depth := 0;
      Frames : Stack := (others => Failure);
      Nonempty, Reads, Outputs, Finished : Boolean := False;
   end record;

   Initial : constant State := (Position => 0, others => <>);

   function Top (S : State) return Event_Kind is
     (if S.Count = 0 then "###,
    Code.invalid.render,
    driver_chars% r###" else S.Frames (S.Count).Kind)
     with Global => null;

   function Lookup (Text : String; S : State; Name : Span) return Event
     with Global => null, Pre => Bounded (Text)
   is
   begin
      if not Valid (Text, Name) then return Failure; end if;
      for I in reverse 1 .. S.Count loop
         if Valid (Text, S.Frames (I).Name) and then Equal_Name
           (Text, Name.First, Name.After, S.Frames (I).Name.First, S.Frames (I).Name.After)
         then return S.Frames (I); end if;
      end loop;
      return Failure;
   end Lookup;

   function Fresh (Text : String; S : State; Name : Span) return Boolean is
     (Valid (Text, Name) and then not Forbidden_Name (Text, Name.First, Name.After)"###,
    renderExcluded a.excluded,
    driver_chars% r###"
      and then Lookup (Text, S, Name).Kind = "###,
    Code.invalid.render,
    driver_chars% r###")
     with Global => null, Pre => Bounded (Text);

   function Declaration (Text : String; S : State; Name : Span) return Event
     with Global => null, Pre => Bounded (Text)
   is
      Mark : constant Span := Identifier (Text, Take (Text, Name.After, "###,
    quoted a.mark,
    driver_chars% r###"));
      Start : constant Literal_Position := Take (Text, Mark.After, "###,
    quoted a.assign,
    driver_chars% r###");
   begin
      if not Fresh (Text, S, Name) then return Failure; end if;
      if Is_Word (Text, Mark, "###,
    quoted a.string,
    driver_chars% r###") then
         declare
            Item : constant Decimal_Result := Literal (Text, Start);
         begin
            if Item.Value /= Buffer_Length then return Failure; end if;
            return ("###,
    Code.buffer.render,
    driver_chars% r###", Take (Text, Item.After, "###,
    quoted a.semi,
    driver_chars% r###"), Name);
         end;
      elsif Is_Word (Text, Mark, "###,
    quoted a.integer,
    driver_chars% r###") then
         return ("###,
    Code.integer.render,
    driver_chars% r###", Take (Text, Number (Text, Start).After, "###,
    quoted a.semi,
    driver_chars% r###"), Name);
      elsif Is_Word (Text, Mark, "###,
    quoted a.boolean,
    driver_chars% r###") then
         return ("###,
    Code.boolean.render,
    driver_chars% r###", Take (Text, Flag (Text, Start), "###,
    quoted a.semi,
    driver_chars% r###"), Name);
      else return Failure;
      end if;
   end Declaration;

   function Comparison (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Equal : constant Literal_Position := Take (Text, Position, "###,
    quoted a.equal,
    driver_chars% r###");
   begin
      return (if Equal /= 0 then Equal else Take (Text, Position, "###,
    quoted a.unequal,
    driver_chars% r###"));
   end Comparison;

   function Prefix_Test (Text : String; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Low : constant Decimal_Result := Number (Text, Take (Text, Position, "###,
    quoted a.left,
    driver_chars% r###"));
      High : constant Decimal_Result := Number (Text, Take (Text, Low.After, "###,
    quoted a.range,
    driver_chars% r###"));
      Item : constant Decimal_Result :=
        Literal (Text, Comparison (Text, Take (Text, High.After, "###,
    quoted a.right,
    driver_chars% r###")));
   begin
      return (if Low.Value = "###,
    digits a.first,
    driver_chars% r###" and then High.Value in "###,
    digits a.first,
    driver_chars% r###" .. Buffer_Length
              and then Item.Value = High.Value then Item.After else 0);
   end Prefix_Test;

   function Atom (Text : String; S : State; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      Negation : constant Literal_Position := Take (Text, Position, "###,
    quoted a.negate,
    driver_chars% r###");
      Name : constant Span :=
        Identifier (Text, (if Negation = 0 then Position else Negation));
      Binding : constant Event := Lookup (Text, S, Name);
   begin
      if Binding.Kind = "###,
    Code.boolean.render,
    driver_chars% r###" then return Name.After;
      elsif Negation /= 0 then return 0;
      elsif Binding.Kind in "###,
    Code.integer.render,
    driver_chars% r###" | "###,
    Code.loopBody.render,
    driver_chars% r###" then
         return Number (Text, Comparison (Text, Name.After)).After;
      elsif Binding.Kind = "###,
    Code.buffer.render,
    driver_chars% r###" then return Prefix_Test (Text, Name.After);
      else return 0;
      end if;
   end Atom;

   --  A condition has at least one atom. Once the first connector selects
   --  a chain, the only other possible continuation is the final "###,
    quoted a.thenK,
    driver_chars% r###".
   function Guard (Text : String; S : State; Position : Literal_Position) return Literal_Position
     with Global => null, Pre => Bounded (Text)
   is
      P : Literal_Position := Atom (Text, S, Position);
      Conjunction : constant Boolean := Take (Text, P, "###,
    quoted a.conjunction,
    driver_chars% r###") /= 0;
      Link, Tail : Literal_Position;
   begin
      while P /= 0 loop
         pragma Loop_Variant (Increases => P);
         Link := (if Conjunction then Take (Text, P, "###,
    quoted a.conjunction,
    driver_chars% r###") else Take (Text, P, "###,
    quoted a.disjunction,
    driver_chars% r###"));
         exit when Link = 0;
         Tail := Atom (Text, S, (if Conjunction then Take (Text, Link, "###,
    quoted a.thenK,
    driver_chars% r###")
                                else Take (Text, Link, "###,
    quoted a.elseK,
    driver_chars% r###")));
         if Tail <= P then return 0; end if;
         P := Tail;
      end loop;
      return Take (Text, P, "###,
    quoted a.thenK,
    driver_chars% r###");
   end Guard;

   function Counted_Loop (Text : String; S : State; Position : Literal_Position) return Event
     with Global => null, Pre => Bounded (Text)
   is
      Name : constant Span := Identifier (Text, Position);
      Low : constant Decimal_Result := Number (Text, Take (Text, Name.After, "###,
    quoted a.inK,
    driver_chars% r###"));
      High : constant Decimal_Result := Number (Text, Take (Text, Low.After, "###,
    quoted a.range,
    driver_chars% r###"));
   begin
      return (if Fresh (Text, S, Name) then
                ("###,
    Code.loopBody.render,
    driver_chars% r###", Take (Text, High.After, "###,
    quoted a.loopK,
    driver_chars% r###"), Name)
              else Failure);
   end Counted_Loop;

   function IO_Call (Text : String; S : State; Position : Literal_Position) return Event
     with Global => null, Pre => Bounded (Text)
   is
      Prefix : constant Literal_Position := Take (Text, Position, "###,
    quoted a.dot,
    driver_chars% r###");
      Put : constant Literal_Position := Take (Text, Prefix, "###,
    quoted a.put,
    driver_chars% r###");
   begin
      if Put /= 0 then
         declare
            Item : constant Decimal_Result := Literal (Text, Take (Text, Put, "###,
    quoted a.left,
    driver_chars% r###"));
         begin
            return ("###,
    Code.outputCall.render,
    driver_chars% r###", Take (Text, Take (Text, Item.After, "###,
    quoted a.right,
    driver_chars% r###"), "###,
    quoted a.semi,
    driver_chars% r###"), No_Name);
         end;
      end if;
      declare
         Child : constant Literal_Position := Take (Text, Take (Text, Prefix, "###,
    quoted a.input,
    driver_chars% r###"), "###,
    quoted a.dot,
    driver_chars% r###");
         Read : constant Literal_Position := Take (Text, Child, "###,
    quoted a.read,
    driver_chars% r###");
         Line : constant Span := Identifier (Text, Take (Text, Read, "###,
    quoted a.left,
    driver_chars% r###"));
         Count : constant Span := Identifier (Text, Take (Text, Line.After, "###,
    quoted a.comma,
    driver_chars% r###"));
         Status : constant Span := Identifier (Text, Take (Text, Count.After, "###,
    quoted a.comma,
    driver_chars% r###"));
         A : constant Event := Lookup (Text, S, Line);
         B : constant Event := Lookup (Text, S, Count);
         C : constant Event := Lookup (Text, S, Status);
      begin
         --  Only whole mutable objects qualify. The buffer has a distinct
         --  type, and the two scalar slots need distinct defining names.
         if A.Kind /= "###,
    Code.buffer.render,
    driver_chars% r###" or else B.Kind /= "###,
    Code.integer.render,
    driver_chars% r###"
           or else C.Kind /= "###,
    Code.integer.render,
    driver_chars% r###" or else B.Name.First = C.Name.First
         then return Failure; end if;
         return ("###,
    Code.readCall.render,
    driver_chars% r###", Take (Text, Take (Text, Status.After, "###,
    quoted a.right,
    driver_chars% r###"), "###,
    quoted a.semi,
    driver_chars% r###"), No_Name);
      end;
   end IO_Call;

   function Close (Text : String; S : State; Position : Literal_Position) return Event
     with Global => null, Pre => Bounded (Text)
   is
   begin
      if not S.Nonempty then return Failure; end if;
      case Top (S) is
         when "###,
    Code.main.render,
    driver_chars% r###" =>
            declare
               Last : constant Literal_Position :=
                 Next (Text, Take (Text, Take (Text, Position, "###,
    quoted a.mainName,
    driver_chars% r###"), "###,
    quoted a.semi,
    driver_chars% r###"));
            begin
               return (if Last = Text'Last + 1 and then S.Reads
                       then ("###,
    Code.finish.render,
    driver_chars% r###", Last, No_Name) else Failure);
            end;
         when "###,
    Code.thenArm.render,
    driver_chars% r###" | "###,
    Code.elseArm.render,
    driver_chars% r###" =>
            return ("###,
    Code.closeBlock.render,
    driver_chars% r###", Take (Text, Take (Text, Position, "###,
    quoted a.ifK,
    driver_chars% r###"), "###,
    quoted a.semi,
    driver_chars% r###"), No_Name);
         when "###,
    Code.loopBody.render,
    driver_chars% r###" =>
            return ("###,
    Code.closeBlock.render,
    driver_chars% r###", Take (Text, Take (Text, Position, "###,
    quoted a.loopK,
    driver_chars% r###"), "###,
    quoted a.semi,
    driver_chars% r###"), No_Name);
         when others => return Failure;
      end case;
   end Close;

   function Read_Event (Text : String; S : State) return Event
     with Global => null, Pre => Bounded (Text)
   is
      Name : constant Span := Identifier (Text, S.Position);
   begin
      if Name = No_Name then return Failure; end if;
      if Top (S) in "###,
    Code.invalid.render,
    driver_chars% r###" .. "###,
    Code.boolean.render,
    driver_chars% r###" then
         if Is_Word (Text, Name, "###,
    quoted a.beginK,
    driver_chars% r###") then return ("###,
    Code.main.render,
    driver_chars% r###", Name.After, No_Name); end if;
         return Declaration (Text, S, Name);
      elsif Is_Word (Text, Name, "###,
    quoted a.endK,
    driver_chars% r###") then return Close (Text, S, Name.After);
      elsif Is_Word (Text, Name, "###,
    quoted a.forK,
    driver_chars% r###") then return Counted_Loop (Text, S, Name.After);
      elsif Is_Word (Text, Name, "###,
    quoted a.ifK,
    driver_chars% r###") then
         return ("###,
    Code.thenArm.render,
    driver_chars% r###", Guard (Text, S, Name.After), No_Name);
      elsif Is_Word (Text, Name, "###,
    quoted a.elsifK,
    driver_chars% r###") then
         if not S.Nonempty or else Top (S) /= "###,
    Code.thenArm.render,
    driver_chars% r###" then return Failure; end if;
         return ("###,
    Code.nextArm.render,
    driver_chars% r###", Guard (Text, S, Name.After), No_Name);
      elsif Is_Word (Text, Name, "###,
    quoted a.elseK,
    driver_chars% r###") then
         if not S.Nonempty or else Top (S) /= "###,
    Code.thenArm.render,
    driver_chars% r###" then return Failure; end if;
         return ("###,
    Code.lastArm.render,
    driver_chars% r###", Name.After, No_Name);
      elsif Is_Word (Text, Name, "###,
    quoted a.nullK,
    driver_chars% r###") then
         return ("###,
    Code.basic.render,
    driver_chars% r###", Take (Text, Name.After, "###,
    quoted a.semi,
    driver_chars% r###"), No_Name);
      elsif Is_Word (Text, Name, "###,
    quoted a.silverIO,
    driver_chars% r###") then
         return IO_Call (Text, S, Name.After);
      elsif Lookup (Text, S, Name).Kind = "###,
    Code.boolean.render,
    driver_chars% r###" then
         return ("###,
    Code.basic.render,
    driver_chars% r###", Take (Text, Flag (Text, Take (Text, Name.After, "###,
    quoted a.assign,
    driver_chars% r###")), "###,
    quoted a.semi,
    driver_chars% r###"), No_Name);
      else return Failure;
      end if;
   end Read_Event;

   function Step (Text : String; S : State) return State
     with Global => null, Pre => Bounded (Text),
       Post => Step'Result.Position = 0
         or else Step'Result.Position in S.Position + 1 .. Text'Last + 1
   is
      Item : constant Event := Read_Event (Text, S);
      Bad : constant State := (S with delta Position => 0);
   begin
      if Item.After not in S.Position + 1 .. Text'Last + 1 then return Bad; end if;
      case Item.Kind is
"###,
    table.flatMap Case.render,
    driver_chars% r###"      end case;
   end Step;

   function Suffix (Text : String; S : State) return Analysis_Result
     with Global => null, Ghost => Static, Pre => Bounded (Text),
       Subprogram_Variant => (Increases => S.Position);
   function Suffix (Text : String; S : State) return Analysis_Result is
     (if S.Position = 0 then Invalid_Analysis
      elsif S.Finished then (True, S.Outputs)
      else (declare After : constant State := Step (Text, S);
            begin (if After.Position = 0 then Invalid_Analysis else Suffix (Text, After))));

   function Normalized (Source : String) return String
     with Global => null, Pre => Source'Length <= Max_Source_Length,
       Post => Normalized'Result'First = 1 and then Normalized'Result'Length = Source'Length
         and then Normalized'Result = Source
   is
      Text : constant String (1 .. Source'Length) := Source;
   begin
      return Text;
   end Normalized;

   function Admissible_Bytes (Source : String) return Boolean is
     (Source'Length in 1 .. Max_Source_Length
      and then (for all C of Source => Is_Allowed_Character (C)))
     with Global => null;

   function Analyze_Model (Source : String) return Analysis_Result is
     (if not Admissible_Bytes (Source) then Invalid_Analysis
      else (declare Text : constant String := Normalized (Source);
            begin Suffix (Text, (Initial with delta Position => Header (Text)))));

   function Analyze (Source : String) return Analysis_Result is
   begin
      if not Admissible_Bytes (Source) then return Invalid_Analysis; end if;
      declare
         Text : constant String := Normalized (Source);
         S : State := (Initial with delta Position => Header (Text));
      begin
         while "###,
    renderTests ts,
    driver_chars% r###" loop
            pragma Loop_Invariant (Static => Suffix (Text, S) = Analyze_Model (Source));
            pragma Loop_Variant (Increases => S.Position);
            S := Step (Text, S);
         end loop;
         return (if S.Position = 0 then Invalid_Analysis else (True, S.Outputs));
      end;
   end Analyze;
end Silver_Input_Profile;
"###]

theorem specification_exact : Source.inputProfileSpec = String.ofList (specification plan) := by
  kernel_exact (Eq.refl Source.inputProfileSpec)

theorem implementation_exact : Source.inputProfileBody =
    String.ofList (implementation plan codes casesTable tests) := by
  kernel_exact (Eq.refl Source.inputProfileBody)

end Silver.LocalInput.Scanner.Native
