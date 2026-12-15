module

public import Silver.ProtectedWhyNativePosition

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
open Code ImageModel.JSON

/-! P is represented by the remaining suffix Item.Data (P .. Item.Last).
For the two digit loops the left component is Item.Data (Start .. P - 1).
The first loop only checks nonemptiness. It never converts a check number. -/

def scanWhile (test : Nat → Bool) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | c :: cs =>
    if test c then
      let tail := scanWhile test cs
      (c :: tail.1, tail.2)
    else ([], c :: cs)

/-- With P at the first byte of a suffix the bound P <= Item.Last
means the suffix is nonempty. Incrementing P consumes exactly its head.
Both P loops execute the predicate rendered after the short circuit. -/
def whileAvailable (test : Expr Nat Bool) : Expr (List Nat) (List Nat × List Nat) :=
  ⟨driver_chars% "while P <= Item.Last and then " ++ test.text ++ driver_chars% " loop P := P + 1; end loop;",
    scanWhile test.run⟩

def scanProgram : Expr (List Nat) (List Nat × List Nat) :=
  whileAvailable ⟨driver_chars% "Item.Data (P) in '0' .. '9'", fun c => decide (48 ≤ c ∧ c ≤ 57)⟩

theorem scan_eq (cs) : scanProgram.run cs = (cs.takeWhile digit, cs.dropWhile digit) := by
  change scanWhile digit cs = _
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [scanWhile, List.takeWhile_cons, List.dropWhile_cons, ih]
    cases digit c <;> rfl

private theorem checkedSlice (a cs : List Nat) :
    (decide (a.length > cs.length) || cs.take a.length != a) = !a.isPrefixOf cs := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true']
  rw [← Bool.not_eq_true, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
  constructor
  · rintro (over | different) same
    · exact (Nat.not_lt_of_ge (List.IsPrefix.length_le (List.prefix_iff_eq_take.mpr same))) over
    · exact different same.symm
  · exact fun h => Or.inr (Ne.symm h)

private theorem checkedFollow (a cs : List Nat) :
    (decide (cs.length ≤ a.length) || cs.take a.length != a) =
      (!a.isPrefixOf cs || (cs.drop a.length).isEmpty) := by
  rw [← checkedSlice]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff_length_eq_zero, List.length_drop]
  constructor
  · rintro (h | h)
    · exact Or.inr (Nat.sub_eq_zero_of_le h)
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | h)
    · exact Or.inl (Nat.le_of_lt h)
    · exact Or.inr h
    · exact Or.inl (Nat.le_of_sub_eq_zero h)

private theorem digits_present (cs : List Nat) :
    (cs.takeWhile digit).isEmpty = !cs.head?.any digit := by
  cases cs with
  | nil => rfl
  | cons c cs => rw [List.takeWhile_cons]; cases h : digit c <;> simp [h]

def literal (tag : Tag) := ['"'] ++ tag.text.toList ++ ['"']

def prefixTest : Expr (List Nat) Bool :=
  let a := ascii (Tag.text .check)
  either ⟨driver_chars% "Item.Last <= Prefix'Length", fun cs => decide (cs.length ≤ a.length)⟩
    ⟨driver_chars% "Item.Data (1 .. Prefix'Length) /= Prefix", fun cs => cs.take a.length != a⟩

def kindTest : Expr (List Nat × List Nat) Bool :=
  let a := ascii (Tag.text .kind)
  let missing : Expr (List Nat × List Nat) Bool := ⟨driver_chars% "P = Start", fun s => s.1.isEmpty⟩
  let short : Expr (List Nat × List Nat) Bool :=
    ⟨driver_chars% "P + Kind'Length - 1 > Item.Last", fun s => decide (a.length > s.2.length)⟩
  let wrong : Expr (List Nat × List Nat) Bool :=
    ⟨driver_chars% "Item.Data (P .. P + Kind'Length - 1) /= Kind", fun s => s.2.take a.length != a⟩
  ⟨(either missing short).text ++ nl 8 ++ driver_chars% "or else " ++ wrong.text,
    (either missing (either short wrong)).run⟩

def registration : Expr (List Nat) (Option (List Nat)) :=
  let first : Expr (List Nat) (List Nat) :=
    ⟨driver_chars% "Start := Prefix'Length + 1;\n      P := Start;", List.drop (ascii (Tag.text .check)).length⟩
  let advance : Expr (List Nat) (List Nat) :=
    ⟨driver_chars% "P := P + Kind'Length;", List.drop (ascii (Tag.text .kind)).length⟩
  ⟨driver_chars% "Registered := False;\n      if " ++ prefixTest.text ++
    driver_chars% " then\n         return False;\n      end if;\n      " ++ first.text ++
    nl 6 ++ scanProgram.text ++ nl 6 ++ driver_chars% "if " ++ kindTest.text ++
    driver_chars% " then return False; end if;\n      Registered := True;\n      " ++ advance.text,
   fun cs =>
     if prefixTest.run cs then none else
     let pair := scanProgram.run (first.run cs)
     if kindTest.run pair then none else some (advance.run pair.2)⟩

theorem registration_eq (cs) : registration.run cs = afterKind cs := by
  simp only [registration, prefixTest, kindTest, either, scan_eq, checkedFollow, checkedSlice,
    digits_present, afterKind]
  generalize pre : ascii (Tag.text .check) = a
  generalize name : ascii (Tag.text .kind) = b
  generalize rest : cs.drop a.length = xs
  cases xs with
  | nil => simp
  | cons c tail =>
    simp only [List.isEmpty_cons, Bool.or_false]
    cases a.isPrefixOf cs <;> cases (c :: tail).head?.any digit <;>
      cases b.isPrefixOf ((c :: tail).dropWhile digit) <;> rfl

/-- A validity bit guards Loc_Line. Failed Number can leave a partial
value there. No admission decision observes it while the bit is clear. -/
structure Site where
  main : Bool := false
  line : Nat := 0

def Site.accepts (s : Site) (row : Nat) : Bool := s.main && row == s.line

def Site.Agrees (s : Site) (loc : Location) : Prop :=
  ∀ row, s.accepts row = (loc.file.matchesText (Tag.text .main) && lineNumber loc.line == some row)

def positionResult (o : Owner) (label : Nat) : Option (Nat × Nat) → Bool
  | none => false
  | some (row,col) => row == label && o.atLocation row col

def coordinates (digits tail : List Nat) : Option (Nat × Nat) := do
  let row ← decimal digits 2147483647
  let 58 :: col := tail | none
  let column ← decimal col 2147483647
  return (row,column)

structure LineArgs where
  owner : Owner
  label : Nat
  digits : List Nat
  tail : List Nat

def lineProgram : Expr LineArgs Bool :=
  let row : Expr LineArgs (Option Nat) :=
    ⟨driver_chars% "OK := Decimal (Item.Data (Start .. P - 1), Line);",
      fun s => decimalProgram.run s.digits⟩
  let bad : Expr (List Nat × Nat × Nat) Bool :=
    either (either ⟨driver_chars% "P >= Item.Last", fun (cs,_,_) => decide (cs.length ≤ 1)⟩
                   ⟨driver_chars% "Item.Data (P) /= ':'", fun (cs,_,_) => cs.head? != some 58⟩)
      ⟨driver_chars% "Line /= Label_Line", fun (_,n,label) => n != label⟩
  let column : Expr (List Nat) (Option Nat) :=
    ⟨driver_chars% "OK := Decimal (Item.Data (P + 1 .. Item.Last), Column);",
      fun cs => decimalProgram.run cs.tail⟩
  let located : Expr (Owner × Nat × Nat) Bool :=
    both ⟨driver_chars% "Info.Main_Name.First /= 0", fun (o,_,_) => o.first != 0⟩
      ⟨driver_chars% "Metadata.Position_At\n        (Source, Info.Units (Metadata.Units.Main_Body), Line, Column) = Info.Main_Name.First",
       fun (o,r,c) => positionAt o r c == o.first⟩
  ⟨row.text ++ driver_chars% "\n      if not OK or else " ++ bad.text ++
    driver_chars% " then\n         return False;\n      end if;\n      " ++ column.text ++
    driver_chars% "\n      return OK and then " ++ located.text ++ [';'],
   fun s => match row.run s with
     | none => false
     | some n => if bad.run (s.tail,n,s.label) then false
       else match column.run s.tail with
         | none => false
         | some c => located.run (s.owner,n,c)⟩

theorem lineProgram_eq (o : Owner) (valid : o.sources.Valid) (label : Nat) (a b : List Nat) :
    lineProgram.run ⟨o,label,a,b⟩ = positionResult o label (coordinates a b) := by
  simp only [lineProgram, either, both, decimal_eq, atLocation_eq o valid, coordinates]
  cases decimal a 2147483647 with
  | none => rfl
  | some n =>
    cases b with
    | nil => rfl
    | cons c cs =>
      by_cases colon : c = 58
      · subst c
        cases cs with
        | nil => rfl
        | cons d ds =>
          by_cases same : n = label
          · subst n
            cases eq : decimal (d :: ds) 2147483647 <;>
              simp [positionResult, eq]
          · cases eq : decimal (d :: ds) 2147483647 <;>
              simp [positionResult, eq, bne, Bool.beq_eq_decide_eq, same]
      · simp [colon, positionResult]

def suffixProgram : Expr (Owner × Nat × Word × List Nat) Bool :=
  let file := ascii (Tag.text .file)
  let short : Expr (List Nat) Bool :=
    ⟨driver_chars% "P + File'Length > Item.Last", fun cs => decide (cs.length ≤ file.length)⟩
  let wrong : Expr (List Nat) Bool :=
    ⟨driver_chars% "Item.Data (P .. P + File'Length - 1) /= File", fun cs => cs.take file.length != file⟩
  let pastFile : Expr (List Nat) (List Nat) :=
    ⟨driver_chars% "P := P + File'Length;\n      Start := P;", List.drop file.length⟩
  ⟨driver_chars% "if Item.Long or else " ++ short.text ++ nl 8 ++ driver_chars% "or else " ++ wrong.text ++
    driver_chars% " then return False; end if;\n      " ++ pastFile.text ++ nl 6 ++ scanProgram.text ++ nl 6 ++
    lineProgram.text,
   fun (o,label,w,cs) => if w.long || (either short wrong).run cs then false else
     let pair := scanProgram.run (pastFile.run cs)
     lineProgram.run ⟨o,label,pair.1,pair.2⟩⟩

theorem suffix_eq (o : Owner) (valid : o.sources.Valid) (label : Nat) (w : Word) (cs : List Nat) :
    suffixProgram.run (o,label,w,cs) = (!w.long && positionResult o label (parsePosition cs)) := by
  let file := ascii (Tag.text .file)
  have parse : parsePosition cs = if file.isPrefixOf cs then
      coordinates ((cs.drop file.length).takeWhile digit) ((cs.drop file.length).dropWhile digit) else none := by
    unfold parsePosition
    change (do guard (file.isPrefixOf cs)
               coordinates ((cs.drop file.length).takeWhile digit) ((cs.drop file.length).dropWhile digit)) = _
    cases file.isPrefixOf cs <;> rfl
  simp only [suffixProgram, either, checkedFollow, scan_eq, lineProgram_eq o valid, parse]
  unfold file
  generalize ascii (Tag.text .file) = tag
  cases tag.isPrefixOf cs <;> cases w.long <;> cases cs.drop tag.length <;> rfl

def ceilingProgram : Expr (Owner × Site × Word) (Option Bool) :=
  ⟨registration.text ++ nl 6 ++ suffixProgram.text,
   fun (o,s,w) => (registration.run w.data).map (fun cs => suffixProgram.run (o,s.line,w,cs))⟩

def ceilingSource : List Char :=
  driver_chars% r###"   function Ceiling_Goal
     (Item : Word; Source : String; Info : Packages.Metadata; Label_Line : Natural;
      Registered : out Boolean) return Boolean
     with Side_Effects;
   function Ceiling_Goal
     (Item : Word; Source : String; Info : Packages.Metadata; Label_Line : Natural;
      Registered : out Boolean) return Boolean
   is
      Prefix : constant String := "### ++ literal .check ++
  driver_chars% ";\n      Kind : constant String := " ++ literal .kind ++
  driver_chars% ";\n      File : constant String := " ++ literal .file ++
  driver_chars% r###";
      P, Start : Positive range 1 .. Max_Word + 1;
      Line, Column : Natural;
      OK : Boolean;
   begin
      "### ++ ceilingProgram.text ++ driver_chars% "\n   end Ceiling_Goal;\n\n"

theorem classify_eq (o : Owner) (valid : o.sources.Valid) (site : Site) (loc : Location)
    (agrees : site.Agrees loc) (w : Word) :
    (ceilingProgram.run (o,site,w)).map (site.main && ·) = classify o loc w := by
  simp only [ceilingProgram, registration_eq, suffix_eq o valid, classify]
  cases afterKind w.data with
  | none => rfl
  | some cs =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases parsePosition cs with
    | none => simp [positionResult]
    | some rc =>
      obtain ⟨r,c⟩ := rc
      have ok := agrees r
      unfold Site.accepts at ok
      simp only [positionResult]
      rw [Bool.and_left_comm site.main, ← Bool.and_assoc site.main, ok]
      simp [Bool.and_assoc]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
