module

public import Silver.LocalInputPolicy
public import Silver.InputReportsSpecSource
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section
namespace Silver.LocalInput.Policy

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def Duty.name : Duty → List Char
  | .lineOutput => driver_chars% "Line_Output"
  | .countOutput => driver_chars% "Count_Output"
  | .statusOutput => driver_chars% "Status_Output"
  | .stopOutput => driver_chars% "Stop_Output"
  | .bytesOutput => driver_chars% "Bytes_Output"
  | .usedOutput => driver_chars% "Used_Output"
  | .readResult => driver_chars% "Read_Result"
  | .dependencies => driver_chars% "Dependencies"
  | .postcondition => driver_chars% "Postcondition"
  | .lineLower => driver_chars% "Line_Lower"
  | .lineUpper => driver_chars% "Line_Upper"
  | .observedByte => driver_chars% "Observed_Byte"
  | .excessByte => driver_chars% "Excess_Byte"
  | .usedInit => driver_chars% "Used_Init"
  | .usedPreserved => driver_chars% "Used_Preserved"
  | .lfInit => driver_chars% "LF_Init"
  | .lfPreserved => driver_chars% "LF_Preserved"
  | .invalidInit => driver_chars% "Invalid_Init"
  | .invalidPreserved => driver_chars% "Invalid_Preserved"
  | .bufferInit => driver_chars% "Buffer_Init"
  | .bufferPreserved => driver_chars% "Buffer_Preserved"
  | .lfIndex => driver_chars% "LF_Index"
  | .invalidIndex => driver_chars% "Invalid_Index"
  | .readPrecondition => driver_chars% "Read_Precondition"
  | .bufferIndex => driver_chars% "Buffer_Index"

def Rule.name : Rule → List Char
  | .initialized => driver_chars% "UNINITIALIZED"
  | .depends => driver_chars% "GLOBAL_WRONG"
  | .post => driver_chars% "VC_POSTCONDITION"
  | .range => driver_chars% "VC_RANGE_CHECK"
  | .init => driver_chars% "VC_LOOP_INVARIANT_INIT"
  | .preserve => driver_chars% "VC_LOOP_INVARIANT_PRESERV"
  | .pre => driver_chars% "VC_PRECONDITION"
  | .index => driver_chars% "VC_INDEX_CHECK"

def File.name : File → List Char
  | .spec => driver_chars% "silver_io-input.ads"
  | .body => driver_chars% "silver_io-input.adb"

namespace Table

/-- Each arm spells one Ada line choice. The invariant variants share
a column. The other variants use disjoint columns on the same line. -/
inductive Arm
  | one (a : Duty)
  | three (a b c : Duty)
  | invariant (initial kept : Duty)
  | indexed (a initial kept : Duty)
  | sliced (initial kept a b : Duty)

def arms : List Arm :=
  [.one .readResult, .three .lineOutput .countOutput .statusOutput, .one .dependencies,
   .three .stopOutput .bytesOutput .usedOutput, .invariant .usedInit .usedPreserved,
   .one .postcondition, .indexed .lfIndex .lfInit .lfPreserved,
   .invariant .invalidInit .invalidPreserved, .one .invalidIndex,
   .sliced .bufferInit .bufferPreserved .lineLower .lineUpper,
   .one .observedByte, .one .readPrecondition, .one .excessByte, .one .bufferIndex]

def Arm.entries : Arm → List Duty
  | .one a => [a]
  | .three a b c | .indexed a b c => [a, b, c]
  | .invariant a b => [a, b]
  | .sliced a b c d => [a, b, c, d]

def pair (i k : Duty) : Bool :=
  decide (i.site = k.site ∧ i.rule = .init ∧ k.rule = .preserve)

def single (a : Duty) : Bool := decide (a.rule ≠ .init ∧ a.rule ≠ .preserve)

def Arm.valid : Arm → Bool
  | .one a => single a
  | .three a b c => single a && single b && single c &&
    decide (a.site.line = b.site.line ∧ a.site.line = c.site.line ∧
      [a.site.column, b.site.column, c.site.column].Nodup)
  | .invariant i k => pair i k
  | .indexed a i k => single a && pair i k &&
    decide (a.site.line = i.site.line ∧ a.site.column ≠ i.site.column)
  | .sliced i k a b => pair i k && single a && single b &&
    decide (i.site.line = a.site.line ∧ i.site.line = b.site.line ∧
      [i.site.column, a.site.column, b.site.column].Nodup)

def Arm.first : Arm → Duty
  | .one a | .three a _ _ | .invariant a _ | .indexed a _ _ | .sliced a _ _ _ => a

theorem arms_valid : arms.all Arm.valid = true ∧
    (arms.map (fun a => a.first.site.line)).Nodup ∧ (arms.flatMap Arm.entries).Nodup := by decide

theorem arms_complete (d : Duty) : d ∈ arms.flatMap Arm.entries := by cases d <;> decide

def literal (s : List Char) : List Char :=
  ['"'] ++ s.flatMap (fun c => if c = '"' then ['"', '"'] else [c]) ++ ['"']

def column (d : Duty) := (toString d.site.column).toList
def choice (d : Duty) := driver_chars% "when " ++ column d ++ driver_chars% " => " ++ d.name
def splitPair (i k : Duty) := driver_chars% "Preserve then " ++ k.name ++
  driver_chars% " else " ++ i.name

def Arm.branch : Arm → List Char
  | .one a => driver_chars% "(if Column = " ++ column a ++ driver_chars% " then " ++ a.name ++
    driver_chars% " else Unknown)"
  | .three a b c => driver_chars% "(case Column is\n            " ++ choice a ++
    driver_chars% ", " ++ choice b ++ driver_chars% ", " ++ choice c ++
    driver_chars% ",\n            when others => Unknown)"
  | .invariant i k => driver_chars% "(if Column /= " ++ column i ++
    driver_chars% " then Unknown elsif " ++ splitPair i k ++ driver_chars% ")"
  | .indexed a i k => driver_chars% "(if Column = " ++ column a ++ driver_chars% " then " ++
    a.name ++ driver_chars% " elsif Column /= " ++ column i ++
    driver_chars% " then Unknown\n                     elsif " ++ splitPair i k ++ driver_chars% ")"
  | .sliced i k a b => driver_chars% "(case Column is\n            when " ++ column i ++
    driver_chars% " => (if " ++ splitPair i k ++ driver_chars% "),\n            " ++
    choice a ++ driver_chars% ", " ++ choice b ++ driver_chars% ", when others => Unknown)"

def Arm.render (a : Arm) : List Char :=
  driver_chars% "         when " ++ (toString a.first.site.line).toList ++
  driver_chars% " => " ++ a.branch ++ driver_chars% ",\n"

def names (sep : List Char) (ds : List Duty) :=
  List.intercalate sep (ds.map fun d => d.name)

def labels (ds : List Duty) := names (driver_chars% ", ") ds

def byRule (k : Rule) := duties.filter fun d => decide (d.rule = k)

def keys (k : Rule) :=
  if k = .initialized then driver_chars% "Initialization"
  else names (driver_chars% " | ") (byRule k)

def ruleOrder : List Rule := [.initialized, .depends, .post, .range, .init, .preserve, .pre, .index]

theorem groups_cover (d : Duty) : d.rule ∈ ruleOrder ∧ d ∈ byRule d.rule := by
  cases d <;> decide

theorem named_ranges :
    byRule .initialized = flow.take 7 ∧
    duties.filter (fun d => decide (d.file = .spec)) = flow.take 6 ++ [.dependencies] ++ proof.take 5 ∧
    (duties.map Duty.name).Nodup ∧ (ruleOrder.map Rule.name).Nodup := by decide

def emitRule (k : Rule) :=
  driver_chars% "         when " ++ keys k ++ driver_chars% " => " ++
    (if k = .preserve then driver_chars% "Preservation" else literal k.name)

def messages := byRule .initialized ++
  [Duty.dependencies, .postcondition, .lineLower, .usedInit, .usedPreserved, .readPrecondition, .observedByte]

def messageGroup (d : Duty) : List Duty :=
  if d.rule = .initialized then [d] else byRule d.rule

theorem messages_complete (d : Duty) : d ∈ messages.flatMap messageGroup := by cases d <;> decide

theorem messages_exact : (messages.flatMap messageGroup).Nodup ∧
    (messages.all fun d => (messageGroup d).all fun item => decide (item.message = d.message)) = true := by
  decide

def emitMessage (d : Duty) :=
  driver_chars% "         when " ++ names (driver_chars% " | ") (messageGroup d) ++
    (if d.rule = .preserve then driver_chars% " =>\n           " else driver_chars% " => ") ++ literal d.message

def specification : List Char :=
  driver_chars% r###"--  The selected reader is fixed by Silver_Library_Sources. Associate
--  every required flow and proof result with its own site in that source.
--  This is independent of report order and the producer's numeric entity IDs.
package Silver_Input_Reports with SPARK_Mode => On is
   type Duty is
     (Unknown,
      "### ++
  List.intercalate (driver_chars% ",\n      ")
    ([flow.take 5, flow.drop 5, proof.take 5, (proof.drop 5).take 4, (proof.drop 9).take 4,
      proof.drop 13].map labels) ++
  driver_chars% r###");
   subtype Flow_Duty is Duty range Line_Output .. Dependencies;
   subtype Proof_Duty is Duty range Postcondition .. Buffer_Index;
   subtype Initialization is Duty range Line_Output .. Read_Result;
   Preservation : constant String := "### ++ literal Rule.preserve.name ++
  driver_chars% r###";

   function Site (Line, Column : Natural; Preserve : Boolean) return Duty is
     (case Line is
"### ++ arms.flatMap Arm.render ++
  driver_chars% r###"         when others => Unknown);

   function File (Item : Duty) return String is
     (if Item in Line_Output .. Used_Output | Dependencies .. Excess_Byte then "### ++
  literal File.spec.name ++ driver_chars% "\n      else " ++ literal File.body.name ++
  driver_chars% r###");

   function Rule (Item : Duty) return String is
     (case Item is
         when Unknown => "",
"### ++ List.intercalate (driver_chars% ",\n") (ruleOrder.map emitRule) ++
  driver_chars% r###");

   function Message (Item : Duty) return String is
     (case Item is
         when Unknown => "",
"### ++ List.intercalate (driver_chars% ",\n") (messages.map emitMessage) ++
  driver_chars% r###");
end Silver_Input_Reports;
"###

theorem spec_exact : Silver.Source.inputReportsSpec = String.ofList specification := by
  kernel_exact (Eq.refl Silver.Source.inputReportsSpec)

end Table
end Silver.LocalInput.Policy
