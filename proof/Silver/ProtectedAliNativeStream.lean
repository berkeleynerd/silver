module

public import Silver.ProtectedAliNativeIgnored

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Why (Word)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-! Normal-return interpretation of the C calls. The two opens succeed,
the independent streams give their respective bytes followed by a negative
EOF, both error indicators are zero, and both closes succeed. Agreement of
the supplied streams, character validation, successful parsing and the
exit at EOF are proved below. -/

structure Stream where
  parser : Parser
  item : Word := {}
  absolutePath : Bool := false

def clean (p : Parser) (absolutePath := false) : Stream := {parser := p, absolutePath}

def forbidden : Fragment (Stream → Char → Bool) :=
  let high : Fragment (Char → Bool) := ⟨driver_chars% "A > 127", fun c => decide (127 < c.toNat)⟩
  let outside : Fragment (Char → Bool) := ⟨driver_chars% "A = 0 or else A > 255",
    fun c => decide (c.toNat = 0 ∨ 255 < c.toNat)⟩
  ⟨outside.source +++ driver_chars% " or else (" +++ high.source +++
    driver_chars% " and then not Absolute_Dependency)",
   fun s c => outside.run c || (high.run c && !s.absolutePath)⟩

def latch : Fragment (Stream → Char → Stream) :=
  let position : Fragment (Parser → Bool) :=
    ⟨driver_chars% "State.Kind = Dependency and then State.Field = 1",
      fun p => decide (p.kind = .dependency ∧ p.field = 1)⟩
  let slash : Fragment (Char → Bool) := ⟨driver_chars% "C = '/'", fun c => decide (c = '/')⟩
  let opening : Fragment (Word → Bool) :=
    ⟨driver_chars% r###"(Item.Last = 0 or else (Item.Last = 1 and then Item.Data (1) = '"'))"###,
      fun item => decide (item.data = [] ∨ item.data = ['"'.toNat])⟩
  ⟨driver_chars% "if " +++ position.source +++ driver_chars% " and then " +++ slash.source +++
    driver_chars% "\n              and then " +++ opening.source +++
    driver_chars% "\n            then\n               Absolute_Dependency := True;\n            end if;",
   fun s c => if position.run s.parser && slash.run c && opening.run s.item then
     {s with absolutePath := true} else s⟩

def delimiter : Fragment (Char → Bool) :=
  ⟨driver_chars% "' ' | ASCII.HT | ASCII.CR | ASCII.LF", fun c => space c || lf c⟩

def appendByte : Fragment (Stream → Char → Stream) :=
  ⟨driver_chars% "if C not in " +++ delimiter.source +++
    driver_chars% " then Append (Item, C); end if;",
   fun s c => if delimiter.run c then s else {s with item := Why.Native.append s.item c.toNat}⟩

abbrev Transition := Job → Bool → Stream → Option Stream

def flush : Fragment Transition :=
  let pending : Fragment (Word → Bool) :=
    ⟨driver_chars% "Item.Last /= 0", fun w => decide (w.data ≠ [])⟩
  let consumeCall : Fragment (Input → Parser → Option Parser) :=
    ⟨driver_chars% r###"Consume_Word (State, Item, Main, Source, Stem, Unit_Name, Object_Name, Info,
                             Main_Functions, Main_Procedures, Evidence);"###, consumeWord.run⟩
  let reset : Fragment (Word → Word) := ⟨driver_chars% "Reset (Item);", Why.Native.reset⟩
  ⟨driver_chars% "if " +++ pending.source +++ driver_chars% " then\n               " +++ consumeCall.source +++
    nl 15 +++ reset.source +++ driver_chars% "\n            end if;",
    fun u m s => if pending.run s.item then
      (consumeCall.run ⟨u, m, s.item⟩ s.parser).map (fun p => {s with parser := p, item := reset.run s.item})
      else some s⟩

def closeLine : Fragment Transition :=
  let ending : Fragment (Parser → Option Parser) :=
    ⟨driver_chars% "End_Line (State);", endLine.run⟩
  let reset : Fragment (Stream → Stream) := ⟨driver_chars% "Absolute_Dependency := False;",
    fun s => {s with absolutePath := false}⟩
  ⟨ending.source +++ nl 15 +++ reset.source,
   fun _ _ s => (ending.run s.parser).map (fun p => reset.run {s with parser := p})⟩

def finish (u : Job) (m : Bool) (s : Stream) : Option Stream :=
  (flush.run u m s).bind (closeLine.run u m)

def tick : Fragment (Job → Bool → Stream → Option Char → Option Stream) :=
  let lineFeed : Fragment (Char → Bool) := ⟨driver_chars% "C = ASCII.LF", lf⟩
  ⟨driver_chars% "elsif " +++ forbidden.source +++ driver_chars% r###" then
            State.Good := False;
         else
            C := Character'Val (A);
            --  GNAT records the absolute configuration path on a D row.
            --  Its bytes, including spaces, cannot name the selected spec.
            "### +++ latch.source +++ nl 12 +++ appendByte.source +++
    driver_chars% "\n         end if;\n         if State.Good and then (EOF or else C in " +++
    delimiter.source +++ driver_chars% ") then\n            " +++ flush.source +++
    driver_chars% "\n            if State.Good and then (EOF or else " +++ lineFeed.source +++
    driver_chars% ") then\n               " +++ closeLine.source +++
    driver_chars% "\n            end if;\n         end if;",
    fun u m s next => match next with
     | none => finish u m s
     | some c =>
       if forbidden.run s c then none else
       let t := appendByte.run (latch.run s c) c
       if delimiter.run c then
         if lineFeed.run c then finish u m t else flush.run u m t
       else some t⟩

def byte (u : Job) (m : Bool) (s : Stream) (c : Char) := tick.run u m s (some c)

def compareLoop (step : Stream → Option Char → Option Stream) :
    Bytes → Bytes → Stream → Option Stream
  | [], [], s => step s none
  | a :: left, b :: right, s =>
    if a ≠ b then none else (step s (some a)).bind (compareLoop step left right)
  | _, _, _ => none

def readerLoop : Fragment (Job → Bool → Bytes → Bytes → Stream → Option Stream) :=
  ⟨driver_chars% r###"while State.Good and then not EOF loop
         A := C_Get (Left); B := C_Get (Right);
         if A /= B then
            State.Good := False;
         elsif A < 0 then
            A := C_Error (Left); B := C_Error (Right);
            EOF := True;
            State.Good := A = 0 and then B = 0;
         "### +++ tick.source +++ driver_chars% "\n      end loop;",
   fun u m => compareLoop (tick.run u m)⟩

theorem readerLoop_eq (u m cs s) :
    readerLoop.run u m cs cs s = (cs.foldlM (byte u m) s).bind (finish u m) := by
  change compareLoop (tick.run u m) cs cs s = _
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [compareLoop, ite_eq_right (by simp), List.foldlM_cons]
    change (byte u m s c).bind _ = ((byte u m s c).bind _).bind _
    cases byte u m s c with
    | none => rfl
    | some q => exact ih q

theorem byte_step (u m s c) :
    byte u m s c = if forbidden.run s c then none else
      let t := latch.run s c
      if space c || lf c then
        if lf c then finish u m t else flush.run u m t
      else some {t with item := Why.Native.append t.item c.toNat} := by
  have splitByte (delim : Bool) (idle extended : Stream) :
      (if forbidden.run s c then none else
        let t := if delim then idle else extended
        if delim then if lf c then finish u m t else flush.run u m t else some t) =
      (if forbidden.run s c then none else
        if delim then if lf c then finish u m idle else flush.run u m idle else some extended) := by
    cases delim <;> rfl
  exact splitByte (space c || lf c) (latch.run s c)
    {latch.run s c with item := Why.Native.append (latch.run s c).item c.toNat}

theorem byte_lf (u m s) : byte u m s '\n' = finish u m s := by
  rw [byte_step]
  have l : latch.run s '\n' = s := by
    simp only [latch, show ('\n' : Char) ≠ '/' by decide, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  rw [l]
  rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
