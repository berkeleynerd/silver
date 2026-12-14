module

public import Silver.ProtectedWhyNativeLoop

@[expose] public section
noncomputable section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
open Code ImageModel

set_option maxRecDepth 5000

def finishCall : Expr Core.State Bool :=
  ⟨driver_chars% "Silver_Image_Model.Finish (Current).Kind /= Silver_Image_Model.Invalid_Model",
    fun s => decide ((FinishNative.commands.eval (FinishNative.initial s.finishView) (·.result)).kind ≠ .invalid)⟩

theorem finish_valid {cs} (document : Document cs) :
    finishCall.run (cs.foldl (ScannerNative.consume (Core.modelHelpers Templates.tables)) {}) = true := by
  simp only [finishCall, FinishNative.eval_model]
  exact document.valid_image

/-- In File.contents the eof and closed observations are the clean read
and close statuses. Only the zero or nonzero distinction is observed. -/
structure EndOfInput where
  last : Int
  readers : Readers
  eof : Bool
  closed : Bool

def status (clean : Bool) : Int := if clean then 0 else 1

def finishProgram : Expr EndOfInput Fields :=
  let error : Expr Bool Int := ⟨driver_chars% "Error := C_Error (File);", status⟩
  let check : Expr (EndOfInput × Int) Bool :=
    both (both (both ⟨driver_chars% "C < 0", fun (s,_) => decide (s.last < 0)⟩
      ⟨driver_chars% "Error = 0", fun (_,n) => n == 0⟩)
      (neg ⟨driver_chars% "Scan.Failed", fun (s,_) => s.readers.machine.scan.frame.result.failed⟩))
      (neg ⟨driver_chars% "Scan.Quoted", fun (s,_) => s.readers.machine.quoted⟩)
  let close : Expr Bool Int := ⟨driver_chars% "C := C_Close (File);", status⟩
  let accepted : Expr (Bool × Int) Bool := both ⟨driver_chars% "Evidence.Model_Checked", Prod.fst⟩
    ⟨driver_chars% "C = 0", fun (_,n) => n == 0⟩
  let ceiling : Expr Machine Bool :=
    ⟨driver_chars% "Evidence.Model_Ceiling := Scan.Found;", fun s => s.scan.frame.result.found⟩
  ⟨error.text ++ nl 6 ++ driver_chars% "Evidence.Model_Checked := " ++ check.text ++
    driver_chars% "\n        and then " ++ finishCall.text ++ [';'] ++ nl 6 ++ close.text ++
    driver_chars% "\n      Evidence.Model_Checked := " ++ accepted.text ++ [';'] ++ nl 6 ++ ceiling.text,
   fun s =>
     let checked := check.run (s,error.run s.eof) && finishCall.run s.readers.image
     ⟨accepted.run (checked,close.run s.closed),ceiling.run s.readers.machine⟩⟩

/-- C_Open on the selected file in the stable private directory.
Failed opens retain their filesystem observation for the two probes. -/
inductive Opened
  | failed (entry : Entry)
  | handle (bytes : List Nat) (clean closed : Bool)

def openCall : Expr File Opened :=
  ⟨driver_chars% "File := C_Open (Interfaces.C.To_C (Path), Interfaces.C.To_C (\"rb\"));",
    fun file => match file with
    | .absent => .failed .missing
    | .inaccessible => .failed .unreadable
    | .contents cs eof closed => .handle cs eof closed⟩

def openedProgram : Expr (List Char × Owner × Opened) Fields :=
  ⟨driver_chars% r###"if File = System.Null_Address then
         --  A genuine zero-VC Main may have no work order. Discriminate that
         --  case from an unreadable file or dangling link in the same private
         --  directory from which both complete Main ALIs have just been read.
         "### ++ absenceProgram.text ++ driver_chars% "\n      end if;\n      " ++
    loopProgram.text ++ nl 6 ++ finishProgram.text,
   fun (path,o,opened) =>
     match opened with
     | .failed entry => absenceProgram.run (path,entry)
     | .handle cs eof closed =>
       let result := loopProgram.run (o,initialReaders.run,cs)
       finishProgram.run ⟨result.1,result.2,eof,closed⟩⟩

def readBody : Expr (List Char × Owner × File) Fields :=
  ⟨initialReaders.text ++ driver_chars% "\n      C, Error : Interfaces.C.int;\n   begin\n      " ++
    openCall.text ++ nl 6 ++ openedProgram.text,
    fun (path,o,file) => openedProgram.run (path,o,openCall.run file)⟩

def readRoutine : Expr (List Char × Owner × File) Fields :=
  enclose (driver_chars% r###"   procedure Read_Model
     (Path, Source : String; Info : Packages.Metadata; Evidence : in out Receipt)
     with Pre => Silver_Platform.Valid_Path (Path);
   procedure Read_Model
     (Path, Source : String; Info : Packages.Metadata; Evidence : in out Receipt)
   is
      use Silver_Libc;
      File : System.Address;
      "###) (driver_chars% "\n   end Read_Model;\n\n") readBody

/-- This is the complete reader section embedded in the checked Ada
body. The executable projection writes both receipt fields. -/
def readProgram : Expr (List Char × Owner × File) Fields :=
  enclose (
  driver_chars% r###"   --  GNAT's typed Why input encodes this path to a verification-condition label
   --  as arrays. Tokens inside a quoted Silver literal cannot act as brackets,
   --  commas or AST tags. Node numbers and the check number vary between runs.
   type Mark is (Left_Array, Right_Array, Left_Object, Right_Object, Comma, Node_Number, Assert_Tag, Location_Tag,
                 Main_File, Line_Number, Label_Tag, Annotation, Other);
   type Marks is array (Positive range <>) of Mark;
   Pattern : constant Marks :=
     ("### ++
  patternSource ++
  driver_chars% r###");
   subtype Field_Number is Natural range 0 .. 10;
"### ++
  initialScan.text ++ decimalSource ++ ceilingSource ++
  scopeSource ++ eventSource ++ byteSource ++
  shellSource) [] readRoutine

theorem readProgram_eval (path : List Char) (o : Owner) (file : File) :
    readProgram.run (path,o,file) = openedProgram.run (path,o,openCall.run file) := rfl

/-- File denotes the observation at path. The argument is also used in
the shell fallback and must designate that same file. -/
def readAt (path : List Char) (o : Owner) (file : File) : Option Bool :=
  (readProgram.run (path,o,file)).receipt

def read (o : Owner) (file : File) : Option Bool :=
  readAt (driver_chars% "obj/gnatprove/main.gnat-json") o file

theorem failed_open (path : List Char) (o : Owner) (entry : Entry) :
    (openedProgram.run (path,o,.failed entry)).receipt =
      match entry with
      | .missing => some false
      | .unreadable | .dangling => none := by
  simp only [openedProgram, absence_eq]
  cases entry <;> rfl

theorem readAt_eq (path : List Char) (o : Owner) (f : File) :
    readAt path o f = read o f := by
  cases f with
  | absent | inaccessible => simp only [read, readAt, readProgram_eval, openCall, failed_open]
  | contents => rfl

theorem checked (o : Owner) (valid : o.sources.Valid)
    (cs : List Nat) (ts : List Token) (ns : List Notice) (required : Bool)
    (document : Document cs) (spelling : Spelling cs ts) (layout : Layout {} ts ns)
    (result : (ns.foldl (count o) {}).result = ⟨required,false⟩) :
    read o (.contents cs true true) = some required := by
  obtain ⟨clean,quoted,found⟩ := native_scan o valid cs ts ns spelling layout (by rw [result])
  have final := found.trans result
  have done := loop_complete o ⟨{},{}⟩ cs (document_bytes document) clean
  simp only [read, readAt, readProgram_eval, openCall, openedProgram, loopProgram, initial_eq, done,
    finishProgram, both, neg, final, quoted, finish_valid document]
  rfl

/-- Native acceptance and the exact ceiling flag are derived from
producer spelling, layout and genuine source coordinates. No assumed
result of Read_Model, Event or Position_At occurs in the statement. -/
theorem read_exact {owner : Owner} {file : File} {ceiling : Bool}
    (valid : owner.sources.Valid) (issued : Emitted owner file ceiling) :
    read owner file = some ceiling := by
  cases issued with
  | absent => simp only [read, readAt, readProgram_eval, openCall, failed_open]
  | @contents cs ts theories document spelling layout located unique =>
    apply checked owner valid cs ts (theories.flatMap Theory.events) _ document spelling layout
    simpa only [Nat.zero_add] using theories_fold owner theories located {} 0 rfl (by simpa using unique)

theorem fields_exact (path : List Char) {owner : Owner} {file : File} {ceiling : Bool}
    (valid : owner.sources.Valid) (issued : Emitted owner file ceiling) :
    readProgram.run (path,owner,file) = ⟨true,ceiling⟩ := by
  have accepted := (readAt_eq path owner file).trans (read_exact valid issued)
  unfold readAt at accepted
  cases eq : readProgram.run (path,owner,file) with
  | mk checked found =>
    rw [eq] at accepted
    cases checked <;> simp [Fields.receipt] at accepted ⊢
    exact accepted

theorem refines {owner : Owner} {file : File} {ceiling : Bool}
    (valid : owner.sources.Valid) (issued : Emitted owner file ceiling) :
    read owner file = Why.read owner file :=
  (read_exact valid issued).trans (Why.read_exact issued).symm

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
