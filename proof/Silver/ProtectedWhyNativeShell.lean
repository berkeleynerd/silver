module

public import Silver.ProtectedWhyNativeWord

@[expose] public section
noncomputable section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
open Code

/-! The caller supplies a valid, NUL-free private workspace path.
Shell_Argument is the active slice Text (1 .. N) throughout the loop.
Each increment of N and write at N extends that slice by one character. -/

def special : Expr Char Bool :=
  ⟨driver_chars% r###"Name (I) in '"' | '\' | '$' | Character'Val (96)"###,
    fun c => c == '"' || c == '\\' || c == '$' || c == Char.ofNat 96⟩

def shellStep : Expr (List Char × Char) (List Char) :=
  let slash : Step (List Char) :=
    ⟨driver_chars% r###"N := N + 1;
            Text (N) := '\';"###, fun cs => cs ++ ['\\']⟩
  let write : Expr (List Char × Char) (List Char) :=
    ⟨driver_chars% "N := N + 1;\n         Text (N) := Name (I);", fun (cs,c) => cs ++ [c]⟩
  ⟨driver_chars% "if " ++ special.text ++ driver_chars% " then\n            " ++ slash.text ++
    driver_chars% "\n         end if;\n         " ++ write.text,
    fun (cs,c) => write.run (if special.run c then slash.run cs else cs,c)⟩

def shellProgram : Expr (List Char) (List Char) :=
  let first : Code (List Char) := ⟨driver_chars% "Text (1) := '\"';", ['"']⟩
  let last : Step (List Char) :=
    ⟨driver_chars% "Text (N + 1) := '\"';\n      return Text (1 .. N + 1);", fun cs => cs ++ ['"']⟩
  ⟨first.text ++ driver_chars% "\n      for I in Name'Range loop\n         pragma Loop_Invariant (N <= 1 + 2 * (I - Name'First));\n         " ++
    shellStep.text ++ driver_chars% "\n      end loop;\n      " ++ last.text,
   fun path => last.run (path.foldl (fun cs c => shellStep.run (cs,c)) first.run)⟩

def shellSource : List Char :=
  driver_chars% r###"   function Shell_Argument (Name : String) return String
     with Pre => Silver_Platform.Valid_Path (Name),
       Post => Shell_Argument'Result'First = 1
         and then Shell_Argument'Result'Length <= 2 * Name'Length + 2;
   function Shell_Argument (Name : String) return String is
      Text : String (1 .. 2 * Name'Length + 2) := (others => ' ');
      N : Positive := 1;
   begin
      "### ++ shellProgram.text ++ driver_chars% "\n   end Shell_Argument;\n\n"

/-- The shell fragment used by this command admits exactly one double
quoted argument. Expansion and unescaped internal quotes are excluded.
libc and the operating system remain external. -/
def readQuoted : List Char → Option (List Char)
  | [] => none
  | c :: cs =>
    if c = '"' then if cs = [] then some [] else none
    else if c = '\\' then
      match cs with
      | d :: ds => if d = '"' ∨ d = '\\' ∨ d = '$' ∨ d = '`' then
          (readQuoted ds).map (d :: ·) else none
      | [] => none
    else if c = '$' ∨ c = '`' then none
    else (readQuoted cs).map (c :: ·)

def argument : List Char → Option (List Char)
  | '"' :: cs => readQuoted cs
  | _ => none

private def escaped (c : Char) : List Char :=
  if c = '"' ∨ c = '\\' ∨ c = '$' ∨ c = '`' then ['\\', c] else [c]

private theorem shell_fold (path cs : List Char) :
    path.foldl (fun acc c => shellStep.run (acc,c)) cs = cs ++ path.flatMap escaped := by
  induction path generalizing cs with
  | nil => simp
  | cons c path ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons]
    simp only [shellStep, special, Bool.or_eq_true, beq_iff_eq, escaped, show Char.ofNat 96 = '`' from rfl]
    by_cases escape : c = '"' ∨ c = '\\' ∨ c = '$' ∨ c = '`'
    · have e : ((c = '"' ∨ c = '\\') ∨ c = '$') ∨ c = '`' := by simpa [or_assoc] using escape
      simp [e, escape]
    · have e : ¬(((c = '"' ∨ c = '\\') ∨ c = '$') ∨ c = '`') := by simpa [or_assoc] using escape
      simp [e, escape]

private theorem quoted_round_trip (path : List Char) :
    readQuoted (path.flatMap escaped ++ ['"']) = some path := by
  induction path with
  | nil => rfl
  | cons c cs ih =>
    by_cases escape : c = '"' ∨ c = '\\' ∨ c = '$' ∨ c = '`'
    · simp only [List.flatMap_cons, escaped, escape, ↓reduceIte, List.cons_append, List.nil_append]
      rw [readQuoted]
      simp [escape, ih]
    · have quote : c ≠ '"' := fun h => escape (Or.inl h)
      have slash : c ≠ '\\' := fun h => escape (Or.inr (Or.inl h))
      have expansion : ¬(c = '$' ∨ c = '`') := fun h => escape (Or.inr (Or.inr h))
      have ordinary : escaped c = [c] := ite_eq_right escape
      rw [List.flatMap_cons, ordinary, List.singleton_append, List.cons_append, readQuoted.eq_def]
      simp only [ite_eq_right quote, ite_eq_right slash, ite_eq_right expansion, ih, Option.map_some]

theorem shell_round_trip (path : List Char) : argument (shellProgram.run path) = some path := by
  simp only [shellProgram, shell_fold, List.cons_append, argument]
  exact quoted_round_trip path

inductive Entry
  | missing
  | unreadable
  | dangling

inductive Probe
  | existing
  | symbolic

def Probe.flag : Probe → Char
  | .existing => 'e'
  | .symbolic => 'L'

def Probe.absent : Probe → Entry → Bool
  | .existing, .unreadable | .symbolic, .dangling => false
  | _, _ => true

def probes := [Probe.existing, Probe.symbolic]

def probeCommand (p : Probe) : List Char :=
  driver_chars% "test ! -" ++ [p.flag] ++ driver_chars% " \"\"$1\"\""

/-- The private directory is stable and searchable. The shell sees the
same single argument in both tests. A nonzero status covers a present
unreadable file and a dangling symbolic link. -/
def systemCall : Expr (List Char × Entry) Int :=
  ⟨driver_chars% r###"C := C_System (Interfaces.C.To_C ("set -- " & Shell_Argument (Path) &
           "; "### ++ List.intercalate (driver_chars% " && ") (probes.map probeCommand) ++
     driver_chars% "\"));",
    fun (path,entry) =>
      if argument (shellProgram.run path) = some path ∧ probes.all (fun p => p.absent entry) then 0 else 1⟩

structure Fields where
  checked : Bool
  ceiling : Bool

def Fields.receipt (s : Fields) : Option Bool :=
  if s.checked then some s.ceiling else none

def absenceProgram : Expr (List Char × Entry) Fields :=
  let checked : Expr Int Bool := ⟨driver_chars% "Evidence.Model_Checked := C = 0;", fun c => c == 0⟩
  let found : Code Bool := ⟨driver_chars% "Evidence.Model_Ceiling := False;", false⟩
  ⟨systemCall.text ++ nl 9 ++ checked.text ++ nl 9 ++ found.text ++ nl 9 ++ driver_chars% "return;",
    fun s => ⟨checked.run (systemCall.run s),found.run⟩⟩

theorem absence_eq (path : List Char) (entry : Entry) :
    absenceProgram.run (path,entry) =
      match entry with
      | .missing => ⟨true,false⟩
      | .unreadable | .dangling => ⟨false,false⟩ := by
  simp only [absenceProgram, systemCall, shell_round_trip, true_and]
  cases entry <;> rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
