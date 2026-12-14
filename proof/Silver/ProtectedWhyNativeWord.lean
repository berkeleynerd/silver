module

public import Silver.ProtectedWhyScope
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native

/-! A shallow embedding of the receipt reader. Each constructor builds a
piece of the Ada body and its transition together. The primitive projections
below name the active part of a Word, so its Last is the length of data.
Native range checks and array capacity obligations are proved in SPARK. -/

structure Code (α : Type) where
  text : List Char
  run : α

abbrev Expr (σ α : Type) := Code (σ → α)
abbrev Step (σ : Type) := Expr σ σ

def nl (indent : Nat) := '\n' :: List.replicate indent ' '

namespace Code

variable {σ α β : Type}

def thenDo (p : Expr σ α) (indent : Nat) (q : Expr α β) : Expr σ β :=
  ⟨p.text ++ nl indent ++ q.text, fun s => q.run (p.run s)⟩

def beside (p : Expr σ α) (q : Expr α β) : Expr σ β :=
  ⟨p.text ++ [' '] ++ q.text, fun s => q.run (p.run s)⟩

def branch (indent : Nat) (test : Expr σ Bool) (yes no : Expr σ α) : Expr σ α :=
  ⟨driver_chars% "if " ++ test.text ++ driver_chars% " then" ++ nl (indent + 3) ++ yes.text ++
    nl indent ++ driver_chars% "else" ++ nl (indent + 3) ++ no.text ++
    nl indent ++ driver_chars% "end if;",
   fun s => if test.run s then yes.run s else no.run s⟩

def both (p q : Expr σ Bool) : Expr σ Bool :=
  ⟨p.text ++ driver_chars% " and then " ++ q.text, fun s => p.run s && q.run s⟩

def either (p q : Expr σ Bool) : Expr σ Bool :=
  ⟨p.text ++ driver_chars% " or else " ++ q.text, fun s => p.run s || q.run s⟩

def neg (p : Expr σ Bool) : Expr σ Bool :=
  ⟨driver_chars% "not " ++ p.text, fun s => !p.run s⟩

def truth (b : Bool) : Expr σ Bool :=
  ⟨if b then driver_chars% "True" else driver_chars% "False", fun _ => b⟩

def equals [BEq α] (p q : Expr σ α) : Expr σ Bool :=
  ⟨p.text ++ driver_chars% " = " ++ q.text, fun s => p.run s == q.run s⟩

def assign (name : List Char) (set : σ → α → σ) (e : Expr σ α) : Step σ :=
  ⟨name ++ driver_chars% " := " ++ e.text ++ [';'], fun s => set s (e.run s)⟩

end Code

open Code

def resetProgram : Step Word :=
  thenDo ⟨driver_chars% "Item.Last := 0;", fun item => {item with data := []}⟩ 6
    (assign (driver_chars% "Item.Long") (fun item b => {item with long := b}) (truth false))

def reset := resetProgram.run

def appendProgram : Expr (Word × Nat) Word :=
  branch 6
    (equals ⟨driver_chars% "Item.Last", fun s => s.1.data.length⟩
      ⟨driver_chars% "Max_Word", fun _ => 4096 + 16⟩)
    ⟨driver_chars% "Item.Long := True;", fun s => {s.1 with long := true}⟩
    -- Extending the active slice writes the newly selected last element.
    ⟨driver_chars% "Item.Last := Item.Last + 1;\n         Item.Data (Item.Last) := C;",
      fun s => {s.1 with data := s.1.data ++ [s.2]}⟩

def append (item : Word) (c : Nat) : Word := appendProgram.run (item, c)

def matchesProgram : Expr (Word × List Nat) Bool :=
  both (neg ⟨driver_chars% "Item.Long", fun s => s.1.long⟩)
    (equals ⟨driver_chars% "Item.Data (1 .. Item.Last)", fun s => s.1.data⟩
      ⟨driver_chars% "Value", Prod.snd⟩)

def matchesText (item : Word) (text : List Nat) : Bool := matchesProgram.run (item, text)

theorem reset_eq (item) : reset item = {} := rfl

theorem append_eq (item c) : append item c = item.append c := by
  simp only [append, appendProgram, branch, equals, beq_iff_eq, Word.append]

theorem matchesText_eq (item text) : matchesText item text = (!item.long && item.data == text) := rfl

def wordSource : List Char :=
  driver_chars% "   procedure Reset (Item : in out Word) with Global => null is\n   begin\n      " ++
  resetProgram.text ++ driver_chars% "\n   end Reset;\n\n" ++
  driver_chars% "   procedure Append (Item : in out Word; C : Character) with Global => null is\n   begin\n      " ++
  appendProgram.text ++ driver_chars% "\n   end Append;\n\n" ++
  driver_chars% "   function Matches (Item : Word; Value : String) return Boolean is\n     (" ++
  matchesProgram.text ++ driver_chars% ");\n\n"

def foldProgram : Expr Nat Nat :=
  let upper : Expr Nat Bool := ⟨driver_chars% "C in 'A' .. 'Z'", fun c => decide (65 ≤ c ∧ c ≤ 90)⟩
  let convert : Expr Nat Nat := ⟨driver_chars% "Character'Val (Character'Pos (C) + 32)", fun c => c + 32⟩
  ⟨driver_chars% "(if " ++ upper.text ++ driver_chars% " then " ++ convert.text ++ driver_chars% " else C)",
    fun c => if upper.run c then convert.run c else c⟩

def foldedProgram : Expr (List Nat) (List Nat) :=
  ⟨driver_chars% "(for I in Text'Range => Fold (Text (I)))", List.map foldProgram.run⟩

def folded := foldedProgram.run

theorem folded_eq (text) : folded text = text.map Why.lower := by
  simp only [folded, foldedProgram, foldProgram, decide_eq_true_eq]
  rfl

def foldedSource : List Char :=
  driver_chars% "   function Fold (C : Character) return Character is\n     " ++ foldProgram.text ++
  driver_chars% "\n     with Global => null;\n   function Folded (Text : String) return String is\n     " ++
  foldedProgram.text ++ driver_chars% r###"
     with Global => null,
       Post => Folded'Result'First = Text'First
         and then Folded'Result'Last = Text'Last
         and then (for all I in Text'Range => Folded'Result (I) = Fold (Text (I)));

"###

/-! Both Decimal and Number stop at the first bad character or
overflow. Their Boolean return is represented by Option.isSome. On
failure the partial out value is dead at both receipt call sites. -/

inductive Bound
  | argument (limit : Nat)
  | natural

def Bound.value : Bound → Nat
  | .argument n => n
  | .natural => 2147483647

def Bound.name : Bound → List Char
  | .argument _ => driver_chars% "Limit"
  | .natural => driver_chars% "Natural'Last"

def overflow (limit : Bound) : Expr (Nat × Nat) Bool :=
  let tooLarge : Expr (Nat × Nat) Bool :=
    ⟨driver_chars% "Value > (" ++ limit.name ++ driver_chars% " - D) / 10",
      fun (value, d) => decide (value > (limit.value - d) / 10)⟩
  match limit with
  | .argument n => either ⟨driver_chars% "D > Limit", fun (_, d) => decide (d > n)⟩ tooLarge
  | .natural => tooLarge

def accumulate (limit : Bound) : Expr (Nat × Nat) (Option Nat) :=
  let update : Expr (Nat × Nat) Nat := ⟨driver_chars% "Value := Value * 10 + D;", fun (v,d) => v * 10 + d⟩
  let check := overflow limit
  ⟨driver_chars% "if " ++ check.text ++ driver_chars% " then" ++
     (match limit with
      | .argument _ => driver_chars% "\n               return False;\n            end if;"
      | .natural => driver_chars% " return False; end if;") ++ nl 12 ++ update.text,
    fun s => if check.run s then none else some (update.run s)⟩

def digitStep (limit : Bound) : Expr (Nat × Nat) (Option Nat) :=
  let char := match limit with
    | .argument _ => driver_chars% "Item.Data (I)"
    | .natural => driver_chars% "C"
  let invalid : Expr Nat Bool :=
    ⟨char ++ driver_chars% " not in '0' .. '9'", fun c => !digit c⟩
  let d : Expr Nat Nat :=
    ⟨driver_chars% "D : constant Natural := Character'Pos (" ++ char ++
      driver_chars% ") - Character'Pos ('0');", fun c => c - 48⟩
  let add := accumulate limit
  ⟨driver_chars% "if " ++ invalid.text ++ driver_chars% " then" ++
    (match limit with
     | .argument _ => driver_chars% "\n            return False;\n         end if;\n         declare\n            "
     | .natural => driver_chars% " return False; end if;\n         declare ") ++
    d.text ++ driver_chars% "\n         begin\n            " ++ add.text ++ driver_chars% "\n         end;",
   fun (v,c) => if invalid.run c then none else add.run (v, d.run c)⟩

def digitsLoop (limit : Bound) : Expr (List Nat × Nat) (Option Nat) :=
  let body := digitStep limit
  ⟨(match limit with
    | .argument _ => driver_chars% "for I in 1 .. Item.Last loop\n         pragma Loop_Invariant (Value <= Limit);"
    | .natural => driver_chars% "for C of Text loop") ++ nl 9 ++ body.text ++
    driver_chars% "\n      end loop;\n      return True;",
    fun (cs, v) => cs.foldlM (fun n c => body.run (n, c)) v⟩

def numberProgram (limit : Nat) : Expr Word (Option Nat) :=
  let invalid : Expr Word Bool :=
    either (either ⟨driver_chars% "Item.Long", Word.long⟩
      ⟨driver_chars% "Item.Last = 0", fun w => w.data.isEmpty⟩)
      (⟨driver_chars% "(Item.Last > 1 and then Item.Data (1) = '0')",
        fun w => decide (w.data.length > 1) && w.data.head? == some 48⟩)
  let loop := digitsLoop (.argument limit)
  ⟨driver_chars% "Value := 0;\n      if " ++ invalid.text ++
    driver_chars% " then\n         return False;\n      end if;\n      " ++ loop.text,
   fun w => if invalid.run w then none else loop.run (w.data, 0)⟩

def number (item : Word) (limit : Nat) := (numberProgram limit).run item

def numberSource : List Char :=
  driver_chars% r###"   function Number (Item : Word; Limit : Natural; Value : out Natural) return Boolean
     with Side_Effects, Post => Value in 0 .. Limit;
   function Number (Item : Word; Limit : Natural; Value : out Natural) return Boolean is
   begin
      "### ++ (numberProgram 0).text ++ driver_chars% "\n   end Number;\n\n"

def decimalProgram : Expr (List Nat) (Option Nat) :=
  let empty : Expr (List Nat) Bool := ⟨driver_chars% "Text'Length = 0", List.isEmpty⟩
  let loop := digitsLoop .natural
  ⟨driver_chars% "Value := 0;\n      if " ++ empty.text ++
    driver_chars% " then return False; end if;\n      " ++ loop.text,
    fun cs => if empty.run cs then none else loop.run (cs, 0)⟩

def decimalSource : List Char :=
  driver_chars% r###"   function Decimal (Text : String; Value : out Natural) return Boolean
     with Side_Effects;
   function Decimal (Text : String; Value : out Natural) return Boolean is
   begin
      "### ++ decimalProgram.text ++ driver_chars% "\n   end Decimal;\n\n"

private theorem value_larger (v : Nat) (cs : List Nat) :
    v ≤ cs.foldl (fun n c => n * 10 + (c - 48)) v := by
  induction cs generalizing v with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

private theorem step_eq (b : Bound) (v c : Nat) :
    (digitStep b).run (v, c) =
      if digit c then
        if v * 10 + (c - 48) ≤ b.value then some (v * 10 + (c - 48)) else none
      else none := by
  cases ok : digit c with
  | false => simp only [digitStep, ok, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  | true =>
    have h := of_decide_eq_true ok
    cases b with
    | argument n =>
      change (if !digit c then none else
        if decide (c - 48 > n) || decide ((n - (c - 48)) / 10 < v)
        then none else some (v * 10 + (c - 48))) =
        if true then (if v * 10 + (c - 48) ≤ n then some (v * 10 + (c - 48)) else none) else none
      simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq, Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      split <;> split <;> first | rfl | omega
    | natural =>
      change (if !digit c then none else
        if decide ((2147483647 - (c - 48)) / 10 < v)
        then none else some (v * 10 + (c - 48))) =
        if true then (if v * 10 + (c - 48) ≤ 2147483647 then some (v * 10 + (c - 48)) else none) else none
      simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      split <;> split <;> first | rfl | omega

private theorem loop_eq (b : Bound) (v : Nat) (cs : List Nat) (initial : v ≤ b.value) :
    (digitsLoop b).run (cs, v) =
      let final := cs.foldl (fun n c => n * 10 + (c - 48)) v
      if cs.all digit then (if final ≤ b.value then some final else none) else none := by
  change cs.foldlM (fun n c => (digitStep b).run (n, c)) v = _
  induction cs generalizing v with
  | nil => simp [initial]
  | cons c cs ih =>
    rw [List.foldlM_cons, List.all_cons, List.foldl_cons]
    simp only [step_eq b v c]
    cases good : digit c with
    | false => simp
    | true =>
      by_cases room : v * 10 + (c - 48) ≤ b.value
      · simp only [room, ↓reduceIte, Bool.true_and]
        exact ih _ room
      · have tooBig := Nat.not_le_of_gt
          (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge room) (value_larger _ cs))
        simp [room, tooBig]

theorem decimal_eq (cs : List Nat) : decimalProgram.run cs = decimal cs 2147483647 := by
  simp only [decimalProgram, decimal]
  rw [loop_eq _ _ _ (Nat.zero_le _)]
  simp only [Bound.value]
  by_cases h : cs.isEmpty = true <;> by_cases h' : cs.all digit = true <;> simp [h, h']
  rfl

theorem number_eq (item : Word) (limit : Nat) :
    number item limit =
      if item.long || (item.data.length > 1 && item.data.head? == some 48) then none
      else decimal item.data limit := by
  simp only [number, numberProgram, decimal, either]
  rw [loop_eq _ _ _ (Nat.zero_le _)]
  simp only [Bound.value]
  by_cases a : item.long = true <;> by_cases b : item.data.isEmpty = true <;>
    by_cases c : item.data.all digit = true <;>
    by_cases d : item.data.length > 1 ∧ item.data.head? = some 48 <;> simp [a, b, c, d]
  rfl

theorem number_source_independent (limit : Nat) : (numberProgram limit).text = (numberProgram 0).text := rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
