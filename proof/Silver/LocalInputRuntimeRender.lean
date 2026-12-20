module

public import Silver.LocalInputRuntime
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.LocalInput.Runtime
open Silver.SourceBridge (expectedTokens)

def modeName : Mode → String
  | .ready => "ready"
  | .eof => "ended"
  | .error => "failed"
  | .lost => "lost"

def stopName : Boundary → String
  | .lf => "delimiter"
  | .eof => "end_of_input"
  | .error => "read_error"
  | .limit => "exhausted"

def Test.render : Test → List String
  | .zero n => ["got", "=", toString n]
  | .different n => ["got", "/=", toString n]
  | .item n => ["item", "=", toString n]
  | .excess => ["i", ">", "capacity", "+", "1"]
  | .invalid => ["invalid"]

def Status.render : Status → List String
  | .constant code => [toString code]
  | .atEOF empty long partialLine =>
    ["(", "if", "i", "=", "1", "then", toString empty, "elsif", "i", ">", "capacity", "+", "1",
      "then", toString long, "else", toString partialLine, ")"]

def blankLine := expectedTokens "Line := (others => ' ');"

def Return.render (path : Return) : List String :=
  (match path.latch with
    | some mode => ["state", ":=", modeName mode, ";"]
    | none => []) ++
  ["status", ":="] ++ path.status.render ++ [";"] ++
  (if path.clear then blankLine else []) ++
  (if path.assignCount then expectedTokens "N := I - 1;" else []) ++
  (match path.setter with
    | some status => ["silver_output_libc", ".", "set_exit_status", "(", toString status, ")", ";"]
    | none => [])

def ReadCall.render (call : ReadCall) : List String :=
  ["got", ":=", "silver_input_libc", ".", "read_byte", "(", toString call.descriptor, ",", "item",
    ",", toString call.count, ")", ";"]

/-- Only the fixed Static observation sites and the verified invariants
have no executable effect. None accepts arbitrary Ada text. -/
inductive Ghost
  | reset | recordByte | stop (kind : Boundary) | invariants
  deriving DecidableEq, Repr

def Ghost.render : Ghost → List String
  | .reset => expectedTokens "Stop := No_Read; Used := 0; Bytes := (others => ' ');"
  | .recordByte => expectedTokens "Used := I; Bytes (I) := Character'Val (Item);"
  | .stop kind => ["stop", ":=", stopName kind, ";"]
  | .invariants =>
    expectedTokens "pragma Loop_Invariant (Static => Used = I - 1);" ++
    expectedTokens "pragma Loop_Invariant (Static => (for all J in 1 .. Used => Bytes (J) /= Character'Val (10)));" ++
    expectedTokens "pragma Loop_Invariant (Static => Invalid = (for some J in 1 .. Used => Character'Pos (Bytes (J)) not in 32 .. 126));" ++
    expectedTokens "pragma Loop_Invariant (Static => (for all J in Line'Range => (if J >= I then Line (J) = ' ' else Line (J) = Bytes (J))));"

def RecordByte.render (action : RecordByte) : List String :=
  Ghost.recordByte.render ++
  expectedTokens "if I <= Capacity then Line (I) := Character'Val (Item); end if;" ++
  ["if", "item", "not", "in", toString action.minimum, "..", toString action.maximum] ++
  expectedTokens "then Invalid := True; end if;"

def header := expectedTokens "procedure Read_Line (Line : out Line_Buffer; N, Status : out Integer)"

def Body.render (body : Body) : List String :=
  expectedTokens "with Interfaces.C; with Silver_Input_Libc; with Silver_Output_Libc;" ++
  expectedTokens "package body Silver_IO.Input with SPARK_Mode => On is use type Interfaces.C.long; use type Interfaces.C.unsigned_char;" ++
  header ++ expectedTokens "is Item : Interfaces.C.unsigned_char := 0; Got : Interfaces.C.long; Invalid : Boolean := False; begin" ++
  blankLine ++ expectedTokens "N := 0;" ++ Ghost.reset.render ++
  expectedTokens "case State is when Ended =>" ++ body.ended.render ++
  expectedTokens "return; when Failed =>" ++ body.failed.render ++
  expectedTokens "return; when Lost =>" ++ body.lost.render ++
  expectedTokens "return; when Ready => null; end case; for I in 1 .. Attempts loop" ++
  Ghost.invariants.render ++ body.call.render ++
  ["if"] ++ body.atEOF.render ++ ["then"] ++ (Ghost.stop .eof).render ++ body.eofReturn.render ++
  expectedTokens "return; elsif" ++ body.onError.render ++ ["then"] ++
  (Ghost.stop .error).render ++ body.errorReturn.render ++
  expectedTokens "return; elsif" ++ body.delimiter.render ++ ["then"] ++ (Ghost.stop .lf).render ++
  ["if"] ++ body.excess.render ++ ["then"] ++ body.longReturn.render ++
  ["elsif"] ++ body.invalid.render ++ ["then"] ++ body.invalidReturn.render ++
  ["else"] ++ body.complete.render ++ expectedTokens "end if; return; end if;" ++
  body.recordByte.render ++ expectedTokens "end loop;" ++
  (Ghost.stop .limit).render ++ body.exhausted.render ++ expectedTokens "end Read_Line; end Silver_IO.Input;"

def specification : List String :=
  expectedTokens "with Ada.Text_IO; package Silver_IO.Input with SPARK_Mode => On is Capacity : constant Positive :=" ++
  [toString width] ++ expectedTokens "; Attempts : constant Positive := Capacity + 48; subtype Line_Buffer is String (1 .. Capacity);" ++
  expectedTokens "type Stream_State is (Ready, Ended, Failed, Lost); State : Stream_State := Ready;" ++
  expectedTokens "type Stop_Kind is (No_Read, Delimiter, End_Of_Input, Read_Error, Exhausted);" ++
  expectedTokens "Stop : Stop_Kind := No_Read with Ghost => Static;" ++
  expectedTokens "Bytes : String (1 .. Attempts) := (others => ' ') with Ghost => Static;" ++
  expectedTokens "Used : Natural range 0 .. Attempts := 0 with Ghost => Static;" ++
  header ++
  expectedTokens "with Global => (In_Out => (Ada.Text_IO.File_System, State), Output => (Stop, Bytes, Used))," ++
  expectedTokens "Always_Terminates => False, Post => (Static => N in 0 .. Capacity and then Status in 0 .. 6" ++
  expectedTokens "and then (for all J in Line'Range => Character'Pos (Line (J)) in 32 .. 126 and then (if J > N then Line (J) = ' '))" ++
  expectedTokens "and then (if Status /= 0 then N = 0)" ++
  expectedTokens "and then (if Status = 0 then N = Used and then Line (1 .. N) = Bytes (1 .. Used))" ++
  expectedTokens "and then (for all J in 1 .. Used => Bytes (J) /= Character'Val (10))" ++
  expectedTokens "and then (if State'Old /= Ready then Stop = No_Read and then Used = 0 and then State = State'Old" ++
  expectedTokens "and then Status = (case State'Old is when Ended => 2, when Failed => 3, when Lost => 4, when Ready => 0)" ++
  expectedTokens "else (case Stop is when No_Read => False," ++
  expectedTokens "when Delimiter => State = Ready and then Used < Attempts and then Status = (if Used > Capacity then 1" ++
  expectedTokens "elsif (for some I in 1 .. Used => Character'Pos (Bytes (I)) not in 32 .. 126) then 6 else 0)," ++
  expectedTokens "when End_Of_Input => State = Ended and then Used < Attempts and then Status = (if Used = 0 then 2 elsif Used > Capacity then 1 else 5)," ++
  expectedTokens "when Read_Error => State = Failed and then Status = 3 and then Used < Attempts," ++
  expectedTokens "when Exhausted => State = Lost and then Status = 4 and then Used = Attempts))); end Silver_IO.Input;"

def binding : List String :=
  expectedTokens "with Ada.Text_IO; with Interfaces.C; package Silver_Input_Libc with SPARK_Mode => On is" ++
  expectedTokens "use type Interfaces.C.size_t; function Read_Byte (Descriptor : Interfaces.C.int;" ++
  expectedTokens "Item : in out Interfaces.C.unsigned_char; Count : Interfaces.C.size_t) return Interfaces.C.long" ++
  expectedTokens "with Import, Convention => C, External_Name => \"read\", Side_Effects, Always_Terminates => False," ++
  expectedTokens "Global => (In_Out => Ada.Text_IO.File_System), Pre => Count = 1; end Silver_Input_Libc;"

end Silver.LocalInput.Runtime
