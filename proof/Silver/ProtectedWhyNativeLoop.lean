module

public import Silver.ProtectedWhyNativeLexer
public import Silver.ProtectedWhyNativeBytes
public import Silver.ProtectedWhyNativeShell

@[expose] public section
noncomputable section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
open Code ImageModel

set_option maxRecDepth 5000

/-- Common defaults of a group of Model_Scan fields in the native
declaration. The lexer token starts at the empty active Word slice. -/
def zeroField (declaration : List Char) : Code Nat :=
  ⟨declaration ++ driver_chars% " := 0;\n      ", 0⟩

def flagField (names : List Char) : Code Bool :=
  ⟨names ++ driver_chars% " : Boolean := False;\n      ", false⟩

def initialScan : Code Machine :=
  let depth := zeroField (driver_chars% "Depth : Silver_Image_Model.Byte_Count")
  let field := zeroField (driver_chars% "Theory_Field, Function_Field, Identifier_Field, Name_Field : Field_Number")
  let tags := flagField (driver_chars% "Theory_Tag, Main_Theory, Function_Tag, Identifier_Tag, Name_Tag, Def")
  let goals := zeroField (driver_chars% "Theory_Goals : Natural range 0 .. 2")
  let bad := flagField (driver_chars% "Theory_Invalid")
  let matched := zeroField (driver_chars% "Matched : Natural range 0 .. Pattern'Last - 1")
  let line := zeroField (driver_chars% "Loc_Line : Natural")
  let main := flagField (driver_chars% "Main_Location")
  let labels := zeroField (driver_chars% "Labels_Depth : Silver_Image_Model.Byte_Count")
  let countLabels := zeroField (driver_chars% "Label_Goals : Natural range 0 .. 2")
  let annotation := flagField (driver_chars% "Has_Annotation, Invalid_Goal")
  let found := flagField (driver_chars% "Found, Failed")
  let bits := flagField (driver_chars% "Quoted, Escaped, Digits_Pending")
  let token : Code Word := ⟨driver_chars% "Token : Word;", {}⟩
  let scope := Scope.mk depth.run field.run field.run field.run field.run tags.run tags.run
    tags.run tags.run tags.run tags.run
  let frame := Frame.mk scope ⟨goals.run,bad.run⟩ ⟨found.run,found.run⟩
  let site := Site.mk main.run line.run
  let group := Labels.mk annotation.run ⟨countLabels.run,annotation.run⟩
  ⟨driver_chars% "   type Model_Scan is record\n      " ++ depth.text ++ field.text ++ tags.text ++
    goals.text ++ bad.text ++ matched.text ++ line.text ++ main.text ++ labels.text ++ countLabels.text ++
    annotation.text ++ found.text ++ bits.text ++ token.text ++ driver_chars% "\n   end record;\n\n",
   ⟨⟨frame,matched.run,site,labels.run,group⟩,bits.run,bits.run,bits.run,token.run⟩⟩

structure Readers where
  image : Core.State
  machine : Machine

def initialReaders : Code Readers :=
  let image : Code Core.State :=
    ⟨driver_chars% "Current : Silver_Image_Model.State := Silver_Image_Model.Initial_State;",
      InitialNative.initialValue {}⟩
  ⟨image.text ++ nl 6 ++ driver_chars% "Scan : Model_Scan;", ⟨image.run,initialScan.run⟩⟩

theorem initial_eq : initialReaders.run = ⟨{},{}⟩ := rfl

def stopTest : Expr (Int × Machine) Bool :=
  either (either ⟨driver_chars% "C < 0", fun (c,_) => decide (c < 0)⟩
    ⟨driver_chars% "C > 255", fun (c,_) => decide (c > 255)⟩)
    ⟨driver_chars% "Scan.Failed", fun (_,s) => s.scan.frame.result.failed⟩

/-- Consume uses the existing interpreted scanner commands and templates.
Both readers get Character'Val of the same C_Get result. -/
def feed : Expr (Owner × Readers × Nat) Readers :=
  let image : Expr (Core.State × Nat) Core.State :=
    ⟨driver_chars% "Silver_Image_Model.Consume (Current, Character'Val (C));",
     fun (s,c) => ScannerNative.consume (Core.modelHelpers Templates.tables) s c⟩
  let why : Expr (Owner × Machine × Nat) Machine :=
    ⟨driver_chars% "Model_Byte (Scan, Character'Val (C), Source, Info);", byteProgram.run⟩
  ⟨image.text ++ nl 9 ++ why.text, fun (o,s,c) => ⟨image.run (s.image,c),why.run (o,s.machine,c)⟩⟩

/-- One C_Get for every byte, and a final negative result. A read error
and clean EOF are distinguished below by C_Error. -/
def readLoop (o : Owner) (s : Readers) : List Nat → Int × Readers
  | [] => (-1,s)
  | c :: cs =>
    if stopTest.run ((c : Int),s.machine) then ((c : Int),s)
    else readLoop o (feed.run (o,s,c)) cs

def loopProgram : Expr (Owner × Readers × List Nat) (Int × Readers) :=
  ⟨driver_chars% "loop\n         C := C_Get (File);\n         exit when " ++ stopTest.text ++
    driver_chars% ";\n         " ++ feed.text ++ driver_chars% "\n      end loop;",
   fun (o,s,cs) => readLoop o s cs⟩

def NoStop (o : Owner) (s : Machine) (cs : List Nat) : Prop :=
  ∀ pre post, cs = pre ++ post → (pre.foldl (byte o) s).scan.frame.result.failed = false

theorem loop_complete (o : Owner) (s : Readers) (cs : List Nat) (bounded : Bytes cs)
    (clean : NoStop o s.machine cs) :
    readLoop o s cs =
      (-1, ⟨cs.foldl (ScannerNative.consume (Core.modelHelpers Templates.tables)) s.image,
           cs.foldl (byte o) s.machine⟩) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have before : s.machine.scan.frame.result.failed = false := clean [] _ rfl
    have range := bounded c List.mem_cons_self
    have go : stopTest.run ((c : Int),s.machine) = false := by
      simp only [stopTest, either, before, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    rw [readLoop, go]
    apply ih
    · exact fun x h => bounded x (List.mem_cons_of_mem c h)
    · intro pre post eq
      exact clean (c :: pre) post (by rw [eq]; rfl)

private theorem tokens_append (l : Lexer) (a b : List Nat) :
    (tokenize l (a ++ b)).2 =
      (tokenize l a).2 ++ (tokenize (tokenize l a).1 b).2 := by
  induction a generalizing l with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, tokenize, ih, List.append_assoc]

theorem native_scan (o : Owner) (valid : o.sources.Valid)
    (cs : List Nat) (ts : List Token) (ns : List Notice)
    (spelling : Spelling cs ts) (layout : Layout {} ts ns)
    (good : (ns.foldl (count o) {}).result.failed = false) :
    NoStop o {} cs ∧ (cs.foldl (byte o) {}).quoted = false ∧
    (cs.foldl (byte o) {}).scan.frame.result = (ns.foldl (count o) {}).result := by
  have initial : Current {} {} {} := by
    constructor <;> simp
  obtain ⟨final,clean⟩ := events_exact o valid {} {} {} ts ns (by unfold Bounded; decide) initial layout
  have steps (xs : List Nat) : ∃ w, xs.foldl (byte o) {} =
      Machine.of (tokenize .between xs).1 ((tokenize .between xs).2.foldl (event o) {}) w :=
    bytes_eq o .between {} {} xs
  constructor
  · intro pre post eq
    have partition : ts = (tokenize .between pre).2 ++ (tokenize (tokenize .between pre).1 post).2 := by
      rw [← tokens_append, ← eq, spelling.lexed]
    obtain ⟨w,before⟩ := steps pre
    rw [before]
    have prefixOK := clean good _ _ partition
    cases (tokenize .between pre).1 <;> exact prefixOK
  · obtain ⟨w,all⟩ := steps cs
    rw [all, spelling.lexed]
    exact ⟨rfl,final⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
