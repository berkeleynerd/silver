module

public import Silver.StaticTaskAliTail
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph.Native
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line Layout Separated Lines space lf octet ascii absolute supportedBytes)
open Ali.Native (capture matchBytes Fragment)
open Ali.Tag (word)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

/-- The mathematical words witness the bytes supplied to Append. The
active word is reset at a separator. The final slot is reused, while
the live tail fields retain exactly the effect of prior completed words
after the first five. The invariants also hold on overflowing fields. -/
structure Stream (α : Type) where
  state : α
  done : Line
  item : Bytes
  stored : Why.Word
  absolutePath : Bool
  tail : Entries.Tail
  active : stored = capture item
  completed : tail = Entries.progress done

variable {α : Type}

def pending (d : α) (done : Line) (item : Bytes) (path : Bool) : Stream α :=
  ⟨d, done, item, capture item, path, Entries.progress done, rfl, rfl⟩

def pathAfterRow : Bool := false

def clean (d : α) : Stream α := pending d [] [] pathAfterRow

def resetSource : Bytes :=
  driver_chars% "Row.Count := 0;\n            Row.Absolute_Dependency := " ++
    (if pathAfterRow then driver_chars% "True" else driver_chars% "False") ++
    driver_chars% ";\n            Row.Tail.Step := Need_Kind;"

def fields (s : Stream α) : Line :=
  if s.item = [] then s.done else s.done ++ [s.item]

def count (row : Line) := min row.length 57

theorem count_enter (row : Line) (w : Bytes) :
    count (row ++ [w]) = if count row < 57 then count row + 1 else count row := by
  split <;> simp only [count, List.length_append, List.length_singleton] at * <;> omega

def latch : Fragment (Stream α → Char → Bool) :=
  ⟨driver_chars% r###"Row.Count = 2 and then C = '/' and then Matches (Row.Fields (1), "### ++
    Ali.Native.quote (word .dependency) ++ driver_chars% r###")
        and then (Row.Fields (2).Last = 0
          or else (Row.Fields (2).Last = 1 and then Row.Fields (2).Data (1) = '"'))"###,
   fun s c =>
     match s.done with
     | [tag] => decide (c = '/') && matchBytes (capture tag) (word .dependency) &&
         decide (s.stored.data = [] ∨ s.stored.data = ['"'.toNat])
     | _ => false⟩

def append : Fragment (Stream α → Char → Stream α) :=
  ⟨driver_chars% r###"if not Row.In_Word then
         Row.In_Word := True;
         if Row.Count < Word_Array'Last then Row.Count := Row.Count + 1; end if;
         Row.Fields (Row.Count).Last := 0;
         Row.Fields (Row.Count).Long := False;
      end if;
      if Row.Count = 0 then return; end if;
      --  Only an absolute configuration dependency can contain high bytes.
      --  Its path may be quoted and contain spaces.
      if "### ++ (latch (α := α)).source ++ driver_chars% r###"
      then
         Row.Absolute_Dependency := True;
      end if;
      declare
         Index : constant Positive := Row.Count;
         Item : Word renames Row.Fields (Index);
      begin
         if Item.Last = Max_Word then
            Item.Long := True;
         else
            Item.Last := Item.Last + 1;
            Item.Data (Item.Last) := C;
         end if;
      end;"###,
   fun s c =>
     {s with item := s.item ++ [c]
             stored := Why.Native.append s.stored c.toNat
             absolutePath := s.absolutePath || latch.run s c
             active := by rw [s.active, Why.Native.append_eq, Ali.Native.capture_append]}⟩

theorem append_pending (d : α) (done : Line) (item : Bytes) (path : Bool) (c : Char) :
    append.run (pending d done item path) c =
      pending d done (item ++ [c]) (path || latch.run (pending d done item path) c) := by
  simp only [append, pending, Why.Native.append_eq, Ali.Native.capture_append]

def closeTail : Fragment (Stream α → Entries.Tail) :=
  ⟨driver_chars% "if Row.In_Word and then Row.Count >= 6 then Tail_Word (Row.Tail, Row.Fields (Row.Count)); end if;",
   fun s => if s.item ≠ [] ∧ 6 ≤ count (fields s) then Entries.tailWord.run s.tail s.stored else s.tail⟩

/-- This transition runs on spaces, tabs, CR, LF and simultaneous EOF.
There is no extra update for an empty word or repeated separators. -/
theorem close_tail (s : Stream α) : closeTail.run s = Entries.progress (fields s) := by
  by_cases empty : s.item = []
  · simp [closeTail, fields, empty, s.completed]
  · have test : 6 ≤ count (fields s) ↔ 5 ≤ s.done.length := by
      simp only [count, fields, empty, ↓reduceIte, List.length_append, List.length_singleton]
      omega
    by_cases full : 5 ≤ s.done.length
    · change (if _ then _ else _) = _
      rw [ite_eq_left ⟨empty, test.mpr full⟩, s.completed, s.active]
      simp only [Entries.progress, fields, empty, ↓reduceIte, List.drop_append_of_le_length full,
        List.foldl_append, List.foldl_cons, List.foldl_nil, Entries.feed]
    · have short : (fields s).length ≤ 5 := by
        simp only [fields, empty, ↓reduceIte, List.length_append, List.length_singleton]
        omega
      change (if _ then _ else _) = _
      rw [ite_eq_right (fun h => full (test.mp h.2)), s.completed]
      simp only [Entries.progress, List.drop_eq_nil_of_le short,
        List.drop_eq_nil_of_le (Nat.le_of_lt (Nat.lt_of_not_ge full))]

def endWord (s : Stream α) : Stream α :=
  ⟨s.state, fields s, [], capture [], s.absolutePath, closeTail.run s, rfl, close_tail s⟩

theorem end_eq (s : Stream α) : endWord s = pending s.state (fields s) [] s.absolutePath := by
  simp only [endWord, pending, close_tail]

abbrev Step (α : Type) := α → Line → Entries.Tail → Option α

def canonical (step : Step α) (d : α) (row : Line) := step d row (Entries.progress row)

def finish (step : Step α) (s : Stream α) : Option (Stream α) :=
  (step s.state (fields s) (closeTail.run s)).map clean

theorem finish_eq (step : Step α) (s : Stream α) :
    finish step s = (canonical step s.state (fields s)).map clean := by
  rw [finish, close_tail, canonical]

def forbidden : Fragment (Stream α → Char → Bool) :=
  ⟨driver_chars% "A = 0 or else A > 255 or else (A > 127 and then not Row.Absolute_Dependency)",
   fun s c => decide (c.toNat = 0 ∨ 255 < c.toNat) ||
     (decide (127 < c.toNat) && !s.absolutePath)⟩

def delimiter : Fragment (Char → Bool) :=
  ⟨driver_chars% "' ' | ASCII.HT | ASCII.CR | ASCII.LF", fun c => space c || lf c⟩

/-- None is reached only on a simultaneous, error-free EOF. It must
dispatch the last row even when there is no terminating LF. -/
inductive RowEnd | eof | newline

def RowEnd.test : RowEnd → Option Char → Bool
  | .eof, c => c.isNone
  | .newline, some c => lf c
  | .newline, none => false

def RowEnd.source : RowEnd → Bytes
  | .eof => driver_chars% "EOF"
  | .newline => driver_chars% "C = ASCII.LF"

def flush : Fragment (Option Char → Bool) :=
  let ends : List RowEnd := [.eof, .newline]
  ⟨List.intercalate (driver_chars% " or else ") (ends.map RowEnd.source),
   fun c => ends.any fun event => event.test c⟩

def byte (step : Step α) (s : Stream α) (c : Char) : Option (Stream α) :=
  if forbidden.run s c then none
  else if delimiter.run c then
    if flush.run (some c) then finish step s else some (endWord s)
  else some (append.run s c)

def compareLoop (step : Step α) : Bytes → Bytes → Stream α → Option (Stream α)
  | [], [], s => if flush.run none then finish step s else some s
  | a :: left, b :: right, s =>
    if a ≠ b then none else (byte step s a).bind (compareLoop step left right)
  | _, _, _ => none

/-- Normal-return C interface. A missing stream or an error at open,
read, EOF or close is represented by the failed path lookup in Assess.
The two streams advance in lockstep through their simultaneous EOF. -/
def readerLoop {β : Type} (dispatch : Fragment (β → Step α)) :
    Fragment (β → Bytes → Bytes → Stream α → Option (Stream α)) :=
  ⟨driver_chars% r###"while State.Good and then not EOF loop
         A := C_Get (Left); B := C_Get (Right);
         if A /= B then
            State.Good := False;
         elsif A < 0 then
            A := C_Error (Left); B := C_Error (Right);
            EOF := True;
            State.Good := A = 0 and then B = 0;
         elsif "### ++ (forbidden (α := α)).source ++ driver_chars% r###" then
            State.Good := False;
         else
            C := Character'Val (A);
         end if;
         if State.Good then
            if EOF or else C in "### ++ delimiter.source ++ driver_chars% r###" then
               "### ++ (closeTail (α := α)).source ++ driver_chars% r###"
               Row.In_Word := False;
            else
               Append (Row, C);
            end if;
         end if;
         if State.Good and then ("### ++ flush.source ++ driver_chars% r###") and then Row.Count > 0 then
            "### ++ dispatch.source ++ driver_chars% r###"
            "### ++ resetSource ++ driver_chars% r###"
         end if;
      end loop;"###,
   fun input => compareLoop (dispatch.run input)⟩

variable {step : Step α} {d e : α} {done row : Line} {b : Bool} {cs : Bytes} {c : Char}

theorem compare_same (step : Step α) (cs : Bytes) (s : Stream α) :
    compareLoop step cs cs s = (cs.foldlM (byte step) s).bind (finish step) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [compareLoop, ite_eq_right (by simp), List.foldlM_cons]
    change (byte step s c).bind _ = ((byte step s c).bind _).bind _
    cases byte step s c with
    | none => rfl
    | some t => exact ih t

theorem same_bytes (step : Step α) {left right : Bytes} {s t : Stream α}
    (accepted : compareLoop step left right s = some t) : left = right := by
  induction left generalizing right s with
  | nil =>
    cases right with
    | nil => rfl
    | cons => contradiction
  | cons a left ih =>
    cases right with
    | nil => contradiction
    | cons b right =>
      rw [compareLoop] at accepted
      split at accepted
      · contradiction
      · rename_i equal
        have first := Decidable.of_not_not equal
        cases next : byte step s a with
        | none => rw [next] at accepted; contradiction
        | some r =>
          have later : compareLoop step left right r = some t := by
            simpa only [next, Option.bind_some] using accepted
          rw [first, ih later]

theorem byte_lf (step : Step α) (s : Stream α) : byte step s '\n' = finish step s := by rfl

theorem byte_space (gap : space c = true) (step : Step α) (s : Stream α) :
    byte step s c = some (endWord s) := by
  simp only [space, Bool.or_eq_true, beq_iff_eq] at gap
  rcases gap with (rfl | rfl) | rfl <;> rfl

private theorem permitted {s : Stream α} (valid : octet c = true)
    (safe : ascii c = true ∨ s.absolutePath = true) : forbidden.run s c = false := by
  change (decide (c.toNat = 0 ∨ 255 < c.toNat) || (decide (127 < c.toNat) && !s.absolutePath)) = false
  obtain ⟨low, high⟩ := of_decide_eq_true valid
  rw [decide_eq_false (show ¬(c.toNat = 0 ∨ 255 < c.toNat) by omega)]
  rcases safe with h | h
  · have within := (of_decide_eq_true h).2
    rw [decide_eq_false (show ¬127 < c.toNat by omega)]
    rfl
  · rw [h]; simp

private theorem data_word {w : Bytes} (valid : ∀ c ∈ w, octet c = true)
    (safe : ∀ c ∈ w, ascii c = true ∨ b = true) (normal : ∀ c ∈ w, space c = false)
    (within : ∀ c ∈ w, lf c = false) (item : Bytes) :
    ∃ b', w.foldlM (byte step) (pending d done item b) =
      some (pending d done (item ++ w) b') ∧ (b = true → b' = true) := by
  induction w generalizing b item with
  | nil => rw [List.append_nil]; exact ⟨b, rfl, id⟩
  | cons c w ih =>
    let b' := b || latch.run (pending d done item b) c
    have keep : b = true → b' = true := by intro h; simp [b', h]
    have first : byte step (pending d done item b) c = some (pending d done (item ++ [c]) b') := by
      have ok := permitted (s := pending d done item b) (valid c (.head _)) (safe c (.head _))
      have plain : delimiter.run c = false := by
        change (space c || lf c) = false
        rw [normal c (.head _), within c (.head _)]
        rfl
      rw [byte, ok, plain, append_pending]
      rfl
    obtain ⟨b'', tail, keep'⟩ := ih (b := b') (fun _ h => valid _ (.tail _ h))
      (fun _ h => (safe _ (.tail _ h)).imp_right keep) (fun _ h => normal _ (.tail _ h))
      (fun _ h => within _ (.tail _ h)) (item ++ [c])
    rw [List.append_assoc, List.singleton_append] at tail
    rw [List.foldlM_cons, first]
    exact ⟨b'', tail, keep' ∘ keep⟩

private theorem absolute_word {w : Bytes} (valid : ∀ c ∈ w, octet c = true)
    (normal : ∀ c ∈ w, space c = false) (within : ∀ c ∈ w, lf c = false)
    (start : absolute w = true) :
    w.foldlM (byte step) (pending d [word .dependency] [] b) =
      some (pending d [word .dependency] w true) := by
  have rest (opening tail : Bytes) (eq : w = opening ++ '/' :: tail)
      (quote : opening = [] ∨ opening = ['"']) :
      w.foldlM (byte step) (pending d [word .dependency] [] b) =
        some (pending d [word .dependency] w true) := by
    subst w
    have sub : tail ⊆ opening ++ '/' :: tail := fun _ h => List.mem_append_right _ (.tail _ h)
    obtain ⟨b', more, keep⟩ := data_word (step := step) (d := d) (done := [word .dependency]) (b := true)
      (fun c h => valid c (sub h)) (fun _ _ => .inr rfl)
      (fun c h => normal c (sub h)) (fun c h => within c (sub h)) (opening ++ ['/'])
    rw [keep rfl, List.append_assoc, List.singleton_append] at more
    rcases quote with rfl | rfl <;> cases b <;> exact more
  unfold absolute at start
  split at start
  · exact rest [] _ rfl (.inl rfl)
  · exact rest ['"'] _ rfl (.inr rfl)
  · contradiction

inductive Safe : Line → Bool → Line → Prop
  | ordinary {done : Line} {b : Bool} {row : Line} : (∀ w ∈ row, w.all ascii = true) → Safe done b row
  | latched {done row : Line} : Safe done true row
  | atFile {b : Bool} {w : Bytes} {row : Line} : absolute w = true → Safe [word .dependency] b (w :: row)
  | atTag {b : Bool} {w : Bytes} {row : Line} : absolute w = true → Safe [] b (word .dependency :: w :: row)

private theorem initial_safe (allowed : supportedBytes row = true) : Safe [] false row := by
  rcases Bool.or_eq_true_iff.mp allowed with ordinary | path
  · exact .ordinary (List.all_eq_true.mp ordinary)
  · split at path
    · exact .atTag path
    · contradiction

private theorem token {w : Bytes} (valid : ∀ c ∈ w, octet c = true)
    (normal : ∀ c ∈ w, space c = false) (within : ∀ c ∈ w, lf c = false)
    (safe : Safe done b (w :: row)) :
    ∃ path, w.foldlM (byte step) (pending d done [] b) = some (pending d done w path) ∧
      Safe (done ++ [w]) path row := by
  cases safe with
  | ordinary words =>
    obtain ⟨path, run, _⟩ := data_word (step := step) (d := d) (done := done) (b := b) valid
      (fun _ h => .inl (List.all_eq_true.mp (words _ (.head _)) _ h)) normal within []
    exact ⟨path, run, .ordinary (fun _ h => words _ (.tail _ h))⟩
  | latched =>
    obtain ⟨path, run, keep⟩ := data_word (step := step) (d := d) (done := done) (b := true)
      valid (fun _ _ => .inr rfl) normal within []
    rw [keep rfl] at run
    exact ⟨true, run, .latched⟩
  | atFile start => exact ⟨true, absolute_word valid normal within start, .latched⟩
  | atTag start =>
    have all : (word .dependency).all ascii = true := by decide
    obtain ⟨path, run, _⟩ := data_word (step := step) (d := d) (done := []) (b := b)
      valid (fun _ h => .inl (List.all_eq_true.mp all _ h)) normal within []
    exact ⟨path, run, .atFile start⟩

private theorem line_words (layout : Separated space cs row)
    (valid : ∀ c ∈ cs, octet c = true) (within : ∀ c ∈ cs, lf c = false)
    (safe : Safe done b row) :
    ∃ t, cs.foldlM (byte step) (pending d done [] b) = some t ∧ t.state = d ∧ fields t = done ++ row := by
  induction layout generalizing done b with
  | empty => exact ⟨_, rfl, rfl, by simp [fields, pending]⟩
  | skip gap _ ih =>
    rw [List.foldlM_cons, byte_space gap]
    exact ih (fun _ h => valid _ (.tail _ h)) (fun _ h => within _ (.tail _ h)) safe
  | last nonempty normal =>
    obtain ⟨path, run, _⟩ := token (step := step) (d := d) valid normal within safe
    exact ⟨_, run, rfl, by simp only [fields, pending, nonempty, ↓reduceIte]⟩
  | @next w c cs ws nonempty normal gap _ ih =>
    obtain ⟨path, run, next⟩ := token (step := step) (d := d)
      (fun _ h => valid _ (List.mem_append_left _ h)) normal
      (fun _ h => within _ (List.mem_append_left _ h)) safe
    have sub : cs ⊆ w ++ c :: cs := fun _ h => List.mem_append_right _ (.tail _ h)
    obtain ⟨t, tail, state, final⟩ := ih (fun _ h => valid _ (sub h)) (fun _ h => within _ (sub h)) next
    rw [List.foldlM_append, run]
    have moved : endWord (pending d done w path) = pending d (done ++ [w]) [] path := by
      simp only [end_eq, fields, pending, nonempty, ↓reduceIte]
    simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, byte_space gap, moved]
    rw [List.append_assoc, List.singleton_append] at final
    exact ⟨t, tail, state, final⟩

theorem run_lines {physical : List Bytes} {rows : List Line} (raw : Separated lf cs physical)
    (valid : ∀ c ∈ cs, octet c = true) (words : Lines physical rows)
    (allowed : ∀ line ∈ rows, supportedBytes line = true)
    (idle : ∀ state, canonical step state [] = some state) :
    (cs.foldlM (byte step) (clean d)).bind (finish step) =
      (rows.foldlM (canonical step) d).map clean := by
  induction raw generalizing d rows with
  | empty =>
    cases words
    change (canonical step d []).map clean = _
    rw [idle]; rfl
  | skip gap _ ih =>
    have lfChar := beq_iff_eq.mp gap
    cases lfChar
    have same : finish step (clean d) = some (clean d) := by
      change (canonical step d []).map clean = _
      rw [idle]; rfl
    rw [List.foldlM_cons, byte_lf, same]
    exact ih (fun _ h => valid _ (.tail _ h)) words allowed
  | last _ within =>
    cases words with
    | @cons _ row _ _ layout tail =>
      cases tail
      obtain ⟨t, run, state, final⟩ := line_words (step := step) (d := d) layout valid within
        (initial_safe (allowed _ (.head _)))
      rw [clean, pathAfterRow, run, Option.bind_some, finish_eq, state, final, List.nil_append]
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  | @next w c cs lines _ within gap _ ih =>
    have lfChar := beq_iff_eq.mp gap
    subst c
    cases words with
    | @cons _ row _ _ layout tail =>
      obtain ⟨t, run, state, final⟩ := line_words (step := step) (d := d) layout
        (fun _ h => valid _ (List.mem_append_left _ h)) within (initial_safe (allowed _ (.head _)))
      rw [List.foldlM_append, show clean d = pending d [] [] false by rfl, run]
      simp only [Option.bind_some, List.foldlM_cons, byte_lf, finish_eq, state,
        final, List.nil_append, Option.bind_eq_bind]
      cases advance : canonical step d row with
      | none => rfl
      | some r =>
        exact ih (d := r) (fun _ h => valid _ (List.mem_append_right _ (.tail _ h))) tail
          (fun _ h => allowed _ (.tail _ h))

theorem decode_layout {β : Type} {final phase : Bytes} {rows : List Line} (same : final = phase)
    (layout : Layout final rows) (dispatch : Fragment (β → Step α)) (input : β)
    (idle : ∀ state, canonical (dispatch.run input) state [] = some state) :
    (readerLoop dispatch).run input final phase (clean d) =
      (rows.foldlM (canonical (dispatch.run input)) d).map clean := by
  obtain ⟨physical, lines, words⟩ := layout.fields
  change compareLoop (dispatch.run input) final phase _ = _
  rw [← same, compare_same]
  exact run_lines lines layout.standard words layout.characters idle

theorem run_layout {β : Type} {final phase : Bytes} {rows : List Line} (same : final = phase)
    (layout : Layout final rows) (dispatch : Fragment (β → Step α)) (input : β)
    (idle : ∀ state, canonical (dispatch.run input) state [] = some state)
    (ok : rows.foldlM (canonical (dispatch.run input)) d = some e) :
    (readerLoop dispatch).run input final phase (clean d) = some (clean e) := by
  rw [decode_layout same layout dispatch input idle, ok]
  rfl

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Native
