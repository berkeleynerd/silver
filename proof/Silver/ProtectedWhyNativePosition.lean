module

public import Silver.ProtectedWhyNativeWord

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
open Code

/-! The driver's original one-based Source is the active prefix of
Sources.Pool. At each iteration carry the previous byte from this
unit only. None stands for I = Unit.First. -/

structure Coordinate where
  row : Nat
  column : Nat
  previous : Option Nat

def Coordinate.point (s : Coordinate) : Point :=
  ⟨s.row, s.column, s.previous == some 13⟩

def targetTest : Expr (Coordinate × Nat × Nat × Nat) Bool :=
  let row : Expr (Coordinate × Nat × Nat × Nat) Bool :=
    ⟨driver_chars% "Row = Line", fun (s,_,line,_) => s.row == line⟩
  let col : Expr (Coordinate × Nat × Nat × Nat) Bool :=
    ⟨driver_chars% "Col = Column", fun (s,_,_,col) => s.column == col⟩
  let crlf : Expr (Coordinate × Nat × Nat × Nat) Bool :=
    ⟨driver_chars% "(Source (I) = ASCII.LF and then I > Unit.First and then Source (I - 1) = ASCII.CR)",
     fun (s,c,_,_) => c == 10 && s.previous == some 13⟩
  ⟨(both row col).text ++ nl 11 ++ driver_chars% "and then " ++ (neg crlf).text,
    (both (both row col) (neg crlf)).run⟩

def advancePosition : Expr (Coordinate × Nat) Coordinate :=
  let inc : Step Coordinate :=
    assign (driver_chars% "Row") (fun s n => {s with row := n}) ⟨driver_chars% "Row + 1", fun s => s.row + 1⟩
  let start : Step Coordinate :=
    assign (driver_chars% "Col") (fun s n => {s with column := n}) ⟨['1'], fun _ => 1⟩
  let cr := thenDo inc 15 start
  let single : Expr Coordinate Bool :=
    ⟨driver_chars% "I = Unit.First or else Source (I - 1) /= ASCII.CR", fun s => s.previous != some 13⟩
  let lf := thenDo (σ := Coordinate)
    ⟨driver_chars% "if " ++ single.text ++ driver_chars% " then" ++ nl 18 ++ inc.text ++
      nl 15 ++ driver_chars% "end if;", fun s => if single.run s then inc.run s else s⟩ 15 start
  let tab : Step Coordinate :=
    assign (driver_chars% "Col") (fun s n => {s with column := n})
      ⟨driver_chars% "((Col - 1) / 8 + 1) * 8 + 1", fun s => ((s.column - 1) / 8 + 1) * 8 + 1⟩
  let next : Step Coordinate :=
    assign (driver_chars% "Col") (fun s n => {s with column := n})
      ⟨driver_chars% "Col + 1", fun s => s.column + 1⟩
  ⟨driver_chars% "case Source (I) is\n            when ASCII.CR =>\n               " ++ cr.text ++
    driver_chars% "\n            when ASCII.LF =>\n               " ++ lf.text ++
    driver_chars% "\n            when ASCII.HT => " ++ tab.text ++
    driver_chars% "\n            when others => " ++ next.text ++ nl 9 ++ driver_chars% "end case;",
   fun (s,c) =>
     let result := if c = 13 then cr.run s else if c = 10 then lf.run s else if c = 9 then tab.run s else next.run s
     {result with previous := some c}⟩

def positionLoop (line column : Nat) (s : Coordinate) (i : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs =>
    if targetTest.run (s,c,line,column) then i
    else positionLoop line column (advancePosition.run (s,c)) (i + 1) cs

private theorem advances (s : Coordinate) (c : Nat) :
    (advancePosition.run (s,c)).point = s.point.advance c := by
  by_cases cr : c = 13
  · subst c; rfl
  by_cases lf : c = 10
  · subst c
    simp only [advancePosition, thenDo, assign, Coordinate.point, Point.advance]
    by_cases prev : s.previous = some 13 <;> simp [prev, bne]
  by_cases tab : c = 9
  · subst c; rfl
  simp only [advancePosition, thenDo, assign, Coordinate.point, Point.advance, cr, lf, tab, ↓reduceIte]
  simp [cr]

theorem loop_position (line column : Nat) (s : Coordinate) (i : Nat) (cs : List Nat) :
    positionLoop line column s i cs = Why.position line column s.point i cs := by
  induction cs generalizing i s with
  | nil => rfl
  | cons c cs ih =>
    rw [positionLoop, Why.position, ih, advances]
    rfl

structure PositionArgs where
  first : Nat
  source : List Nat
  unit : ApplicationUnits.Span
  line : Nat
  column : Nat

def badBounds : Expr PositionArgs Bool :=
  let first : Expr PositionArgs Bool := ⟨driver_chars% "Source'First /= 1", fun a => a.first != 1⟩
  let long : Expr PositionArgs Bool :=
    ⟨driver_chars% "Source'Length > Units.Max_Source_Length", fun a => decide (a.source.length > maxSourceLength)⟩
  let after : Expr PositionArgs Bool :=
    ⟨driver_chars% "Unit.After > Source'Length + 1", fun a => decide (a.unit.after > a.source.length + 1)⟩
  let row : Expr PositionArgs Bool := ⟨driver_chars% "Line = 0", fun a => a.line == 0⟩
  let col : Expr PositionArgs Bool := ⟨driver_chars% "Column = 0", fun a => a.column == 0⟩
  let shape := either first long
  let point := either (either after row) col
  ⟨shape.text ++ nl 8 ++ driver_chars% "or else " ++ point.text, (either shape point).run⟩

def positionProgram : Expr PositionArgs Nat :=
  let selected : Expr PositionArgs (List Nat) :=
    ⟨driver_chars% "Unit.First .. Unit.After - 1",
      fun a => (a.source.drop (a.unit.first - 1)).take (a.unit.after - a.unit.first)⟩
  ⟨driver_chars% "Row, Col : Positive := 1;\n   begin\n      if " ++ badBounds.text ++
    driver_chars% "\n      then\n         return 0;\n      end if;\n      for I in " ++ selected.text ++
    driver_chars% r###" loop
         pragma Loop_Invariant (Row <= 1 + (I - Unit.First));
         pragma Loop_Invariant (Col <= 1 + 8 * (I - Unit.First));
         if "### ++ targetTest.text ++ driver_chars% "\n         then\n            return I;\n         end if;\n         " ++
    advancePosition.text ++ driver_chars% "\n      end loop;\n      return 0;",
   fun a => if badBounds.run a then 0
      else positionLoop a.line a.column ⟨1,1,none⟩ a.unit.first (selected.run a)⟩

/-- Bind a body to its enclosing declarations and named terminator.
The enclosing text contributes no additional executable statements. -/
def Code.enclose {α : Type} (head tail : List Char) (body : Code α) : Code α :=
  ⟨head ++ body.text ++ tail, body.run⟩

def positionRoutine : Expr PositionArgs Nat :=
  enclose (driver_chars% r###"   function Position_At
     (Source : String; Unit : Units.Span; Line, Column : Natural) return Natural
   is
      "###) (driver_chars% "\n   end Position_At;\n\n") positionProgram

def positionSource : List Char := positionRoutine.text

def positionAt (o : Owner) (line column : Nat) :=
  positionRoutine.run ⟨1, o.sources.pool.take o.sources.used, o.sources.units .mainBody, line, column⟩

theorem positionAt_eq (o : Owner) (valid : o.sources.Valid) (line column : Nat) :
    positionAt o line column =
      if line == 0 || column == 0 then 0
      else Why.position line column {} (o.sources.units .mainBody).first
        (o.sources.unitSource .mainBody) := by
  have length : (o.sources.pool.take o.sources.used).length = o.sources.used := by
    simp only [List.length_take, valid.1.1, Nat.min_eq_left valid.1.2.1]
  have first := (o.sources.span_bounds valid .mainBody).1
  have after := (o.sources.span_bounds valid .mainBody).2.2
  have wide := valid.1.2.1
  have selected :
      ((o.sources.pool.take o.sources.used).drop ((o.sources.units .mainBody).first - 1)).take
        ((o.sources.units .mainBody).after - (o.sources.units .mainBody).first) =
        o.sources.unitSource .mainBody := by
    rw [ApplicationUnits.Bundle.unitSource, List.drop_take, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  simp only [positionAt, positionRoutine, enclose, positionProgram, badBounds, either, length, Nat.not_lt_of_ge after,
    Nat.not_lt_of_ge wide, decide_false, selected, loop_position]
  rfl

theorem atLocation_eq (o : Owner) (valid : o.sources.Valid) (line column : Nat) :
    (o.first != 0 && positionAt o line column == o.first) = o.atLocation line column := by
  rw [positionAt_eq o valid, Owner.atLocation]
  by_cases name : o.first = 0
  · simp [name]
  by_cases row : line = 0 <;> by_cases col : column = 0 <;>
    simp [bne, Bool.beq_eq_decide_eq, name, row, col, Ne.symm name]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
