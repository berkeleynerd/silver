module

public import Silver.StaticTaskAliEntries
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph.Entries
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)
open Ali.Native (Fragment quote)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def Item.label : Item → Bytes
  | .queue => driver_chars% "Queue"
  | .root => driver_chars% "Unit_Globals"
  | .procedure => driver_chars% "Procedure_Globals"
  | .entry => driver_chars% "Entry_Globals"
  | .first => driver_chars% "First_Worker"
  | .second => driver_chars% "Second_Worker"

def entryMatch : Fragment (Env → Item → Line → Tail → Bool) :=
  ⟨driver_chars% r###"   function Entry_Match
     (Item : Entry_Item; Row : Line; Main : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
      Object_Name : constant String := Unit_Name & "### ++ quote separator.toList ++
    driver_chars% r###" & Spelling (Source, Info.Protected_Object);
      Entry_Name : constant String := Object_Name & "### ++ quote separator.toList ++
    driver_chars% r###" & Spelling (Source, Info.Routines (2).Spec_Name);
   begin
      if Item = Queue then
         return Row.Count = 4 and then Matches (F (2), "### ++ quote queueTag ++
    driver_chars% r###")
           and then Matches (F (3), Entry_Name) and then Matches (F (4), "### ++ quote zero ++
    driver_chars% r###");
      elsif Row.Count /= 6 or else not Matches (F (2), "### ++ quote globalsTag ++
    driver_chars% r###")
        or else not Matches (F (4), "### ++ quote localTag ++
    driver_chars% r###") or else not Matches (F (5), "### ++ quote flag ++ driver_chars% r###")
        or else Row.Tail.Step /= Done
      then
         return False;
      elsif Item = Unit_Globals then
         return Matches (F (3), (if Main then "### ++ quote Ali.mainName ++ driver_chars% r###" else Unit_Name))
           and then Matches (Row.Tail.Entity, (if Main then "### ++ quote procedureKind ++
    driver_chars% " else " ++ quote packageKind ++ driver_chars% r###"))
           and then not Row.Tail.One;
      elsif Item in Procedure_Globals | Entry_Globals then
         declare
            R : constant Packages.Routine_Index := (if Item = Procedure_Globals then 1 else 2);
         begin
            return Matches (F (3), Object_Name & "### ++ quote actionSuffix.toList ++
    driver_chars% r###" & Spelling (Source, Info.Routines (R).Spec_Name))
              and then Matches (Row.Tail.Entity, (if R = 1 then "### ++ quote procedureKind ++
    driver_chars% " else " ++ quote entryKind ++ driver_chars% r###"))
              and then not Row.Tail.One;
         end;
      else
         declare
            I : constant Tasks.Worker_Index := (if Item = First_Worker then 1 else 2);
            Worker_Name : constant String := Unit_Name & "### ++ quote separator.toList ++
    driver_chars% r###" & Spelling (Source, Workers.Items (I).Declaration);
         begin
            return Matches (F (3), Worker_Name & "### ++ quote taskSuffix.toList ++
    driver_chars% r###") and then Matches (Row.Tail.Entity, "### ++ quote taskKind ++ driver_chars% r###")
              and then Row.Tail.One = (Workers.Items (I).Target = 2)
              and then (not Row.Tail.One or else Matches (Row.Tail.Target, Entry_Name));
         end;
      end if;
   end Entry_Match;"###,
   fun e k => testTail (expect e k)⟩

def relevant (e : Env) : Line → Bool
  | tag :: kind :: _ =>
    tag == graphTag.toList && (kind == queueTag || (e.has && kind == globalsTag))
  | _ => false

def selected (e : Env) : Line → Bool
  | tag :: kind :: _ =>
    field tag graphTag.toList && (field kind queueTag || (e.has && field kind globalsTag))
  | _ => false

theorem selected_eq (e : Env) (row : Line) : selected e row = relevant e row := by
  match row with
  | [] | [_] => rfl
  | tag :: kind :: _ =>
    apply Bool.eq_iff_iff.mpr
    simp only [selected, relevant, Bool.and_eq_true, Bool.or_eq_true, field, beq_iff_eq,
      literal_match (value := graphTag.toList) (by decide),
      literal_match (value := queueTag) (by decide),
      literal_match (value := globalsTag) (by decide)]

/-- Independent physical layout of the additional records. Opaque rows
and arbitrary interleavings with the direct graph are permitted. -/
inductive Layout (e : Env) : List Line → List Item → Prop
  | nil : Layout e [] []
  | skip {row rows ks} : relevant e row = false → Layout e rows ks → Layout e (row :: rows) ks
  | keep {row rows k ks} : required.run e k = true → Shape (expect e k) row →
      Layout e rows ks → Layout e (row :: rows) (k :: ks)

def Census (e : Env) (rows : List Line) : Prop :=
  ∃ ks, Layout e rows ks ∧ ks.Nodup ∧ ∀ k, k ∈ ks ↔ required.run e k = true

def Capacity (e : Env) : Prop := ∀ k, required.run e k = true → Fits (expect e k)
def Unique (e : Env) : Prop :=
  ∀ j k, required.run e j = true → required.run e k = true →
    (expect e j).head = (expect e k).head → j = k

abbrev Seen := List Item

def findTail (e : Env) (row : Line) (tail : Tail) : Option Item :=
  slots.find? fun k => required.run e k && entryMatch.run e k row tail

def find (e : Env) (row : Line) := findTail e row (progress row)

def inspect : Fragment (Env → Seen → Line → Tail → Option Seen) :=
  ⟨driver_chars% "elsif Matches (F (2), " ++ quote queueTag ++ driver_chars% r###")
        or else (Has_Entry and then Matches (F (2), "### ++ quote globalsTag ++ driver_chars% r###"))
      then
         for Item in Entry_Item loop
            if Required (Item, Main, Has_Entry)
              and then Entry_Match (Item, Row, Main, Source, Unit_Name, Info, Workers)
            then
               State.Good := not State.Seen (Item);
               State.Seen (Item) := True;
               return;
            end if;
         end loop;
         State.Good := False;
         return;"###,
   fun e seen row tail =>
     if selected e row then
       match findTail e row tail with
       | none => none
       | some k => if k ∈ seen then none else some (k :: seen)
     else some seen⟩

def advance (e : Env) (s : Seen) (row : Line) :=
  if selected e row then
    match find e row with
    | none => none
    | some k => if k ∈ s then none else some (k :: s)
  else some s

theorem inspect_eq (e : Env) (s : Seen) (row : Line) :
    inspect.run e s row (progress row) = advance e s row := rfl

def coverage : Fragment (Env → Seen → Bool) :=
  ⟨driver_chars% "for all Item in Entry_Item => State.Seen (Item) = Required (Item, Main, Has_Entry)",
   fun e seen => slots.all fun k => decide (k ∈ seen) == required.run e k⟩

def audit (e : Env) (rows : List Line) : Bool :=
  match rows.foldlM (advance e) [] with
  | some seen => coverage.run e seen
  | none => false

variable {e : Env} {row : Line} {rows : List Line} {s t : Seen} {k : Item}

theorem coverage_exact : coverage.run e t = true ↔ ∀ k, k ∈ t ↔ required.run e k = true := by
  constructor
  · intro ok i
    have answer := beq_iff_eq.mp (List.all_eq_true.mp ok i (member i))
    exact ⟨fun h => answer ▸ decide_eq_true h,
      fun h => of_decide_eq_true (answer.trans h)⟩
  · intro all
    exact List.all_eq_true.mpr fun i _ =>
      beq_iff_eq.mpr (Bool.eq_iff_iff.mpr
        ⟨fun h => (all i).mp (of_decide_eq_true h), fun h => decide_eq_true ((all i).mpr h)⟩)

theorem find_exact (found : find e row = some k) :
    required.run e k = true ∧ Shape (expect e k) row := by
  unfold find findTail at found
  have ok := List.find?_some found
  have h := Bool.and_eq_true_iff.mp ok
  exact ⟨h.1, ((test_exact _ _).mp h.2).1⟩

theorem scan_sound (scan : rows.foldlM (advance e) s = some t) (valid : s.Nodup) :
    ∃ ks, Layout e rows ks ∧ t = ks.reverse ++ s ∧ t.Nodup := by
  induction rows generalizing s with
  | nil =>
    have same : s = t := by simpa using scan
    subst t
    exact ⟨[], .nil, rfl, valid⟩
  | cons a rest ih =>
    rw [List.foldlM_cons] at scan
    by_cases keep : relevant e a = true
    · have used := (selected_eq e a).trans keep
      cases found : find e a with
      | none => simp [advance, used, found] at scan
      | some key =>
        by_cases previous : key ∈ s
        · simp [advance, used, found, previous] at scan
        · have next : rest.foldlM (advance e) (key :: s) = some t := by
            simpa only [advance, used, found, previous, ↓reduceIte, Option.bind_eq_bind,
              Option.bind_some] using scan
          obtain ⟨ks, parsed, final, nodup⟩ := ih next (List.nodup_cons.mpr ⟨previous, valid⟩)
          obtain ⟨enabled, actual⟩ := find_exact found
          exact ⟨key :: ks, .keep enabled actual parsed, by simp [final], nodup⟩
    · have unused : relevant e a = false := Bool.eq_false_iff.mpr keep
      have next : rest.foldlM (advance e) s = some t := by
        simpa only [advance, selected_eq, unused, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
          Option.bind_some] using scan
      obtain ⟨ks, parsed, final, nodup⟩ := ih next valid
      exact ⟨ks, .skip unused parsed, final, nodup⟩

/-- Matching phases must also satisfy the census for the supplied environment.
The audit rejects duplicate keys. A second entry caller would disagree with
the worker targets of an admitted original. -/
theorem audit_sound (ok : audit e rows = true) : Census e rows := by
  cases h : rows.foldlM (advance e) [] with
  | none => simp [audit, h] at ok
  | some seen =>
    obtain ⟨ks, parsed, rfl, nodup⟩ := scan_sound h (by simp)
    have full := coverage_exact.mp (by simpa [audit, h] using ok : coverage.run e (ks.reverse ++ []) = true)
    exact ⟨ks, parsed, by simpa [List.nodup_iff_count_of_mem] using nodup, by simpa using full⟩

private theorem choose {α} (f : α → Bool) (xs : List α) {key : α}
    (present : key ∈ xs) (hit : f key = true) (unique : ∀ other, f other = true → other = key) :
    xs.find? f = some key := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases yes : f a = true
    · rw [List.find?_cons_of_pos yes, unique a yes]
    · have other : key ≠ a := by rintro rfl; contradiction
      rw [List.find?_cons_of_neg yes]
      exact ih (List.mem_of_ne_of_mem other present)

theorem found (capacity : Capacity e) (unique : Unique e) (enabled : required.run e k = true)
    (printed : Shape (expect e k) row) : find e row = some k := by
  unfold find findTail
  apply choose _ _ (member k)
  · exact Bool.and_eq_true_iff.mpr ⟨enabled, (test_exact _ _).mpr ⟨printed, capacity _ enabled⟩⟩
  · intro j hit
    obtain ⟨active, checked⟩ := Bool.and_eq_true_iff.mp hit
    have other := ((test_exact _ _).mp checked).1
    exact unique _ _ active enabled ((shape_head other).symm.trans (shape_head printed))

theorem kept (enabled : required.run e k = true) (printed : Shape (expect e k) row) :
    relevant e row = true := by
  have has := (Bool.and_eq_true_iff.mp enabled).1
  cases hx : expect e k with
  | queue name =>
    rw [hx] at printed
    rw [printed]
    rfl
  | globals owner entity target =>
    rw [hx] at printed
    obtain ⟨ws, rfl, _⟩ := printed
    change (true && (false || (e.has && true))) = true
    rw [has]; rfl

theorem scan_complete {ks} (capacity : Capacity e) (unique : Unique e)
    (parsed : Layout e rows ks) (fresh : (ks.reverse ++ s).Nodup) :
    rows.foldlM (advance e) s = some (ks.reverse ++ s) := by
  induction parsed generalizing s with
  | nil => rfl
  | @skip row rows ks ignored _ ih =>
    have skip : advance e s row = some s := by simp [advance, selected_eq, ignored]
    rw [List.foldlM_cons, skip]
    exact ih fresh
  | @keep row rows k ks enabled actual _ ih =>
    have eq : (k :: ks).reverse ++ s = ks.reverse ++ k :: s := by simp
    rw [eq] at fresh ⊢
    have new : k ∉ s := (List.nodup_cons.mp (List.nodup_append.mp fresh).2.1).1
    have step : advance e s row = some (k :: s) := by
      simp [advance, selected_eq, kept enabled actual, found capacity unique enabled actual, new]
    rw [List.foldlM_cons, step]
    exact ih fresh

theorem audit_complete (capacity : Capacity e) (unique : Unique e) (printed : Census e rows) :
    audit e rows = true := by
  obtain ⟨ks, parsed, fresh, requiredKeys⟩ := printed
  have scan := scan_complete (s := []) capacity unique parsed (by simpa [List.nodup_iff_count_of_mem] using fresh)
  rw [audit, scan]
  exact coverage_exact.mpr (by simpa using requiredKeys)

theorem filter_blank (e : Env) (rows : List Line) (s : Seen) :
    (rows.filter fun line => !line.isEmpty).foldlM (advance e) s =
      rows.foldlM (advance e) s := by
  induction rows generalizing s with
  | nil => rfl
  | cons a rows ih =>
    cases a with
    | nil =>
      rw [List.foldlM_cons, List.filter_cons, ite_eq_right (by decide)]
      exact ih s
    | cons x xs =>
      rw [List.filter_cons, ite_eq_left (by rfl), List.foldlM_cons, List.foldlM_cons]
      cases advance e s (x :: xs) with
      | none => rfl
      | some next => exact ih next

private def signature : Item → Option Bytes
  | .queue => none
  | .root => some packageKind
  | .procedure => some procedureKind
  | .entry => some entryKind
  | .first | .second => some taskKind

private theorem signed (ns : Names) (has : Bool) (k : Item) :
    (expect ⟨false, has, ns⟩ k).head[5]? = signature k := by cases k <;> rfl

/-- Procedure, entry and package records have different kinds. The only
two equal kinds in a unit belong to distinct instance-row owners. -/
theorem owner_unique {ns : Names} {m has : Bool} {actions workers : Nat}
    (both : has = true → 2 ≤ workers) (identified : Distinct ns m actions workers) :
    Unique ⟨m, has, ns⟩ := by
  intro j k a b same
  cases m with
  | true =>
    have left : j = .root := by simpa [required] using (Bool.and_eq_true_iff.mp a).2
    have right : k = .root := by simpa [required] using (Bool.and_eq_true_iff.mp b).2
    exact left.trans right.symm
  | false =>
    have labels := congrArg (fun row : Line => row[5]?) same
    change (expect ⟨false, has, ns⟩ j).head[5]? = (expect ⟨false, has, ns⟩ k).head[5]? at labels
    rw [signed, signed] at labels
    have diff : (ns.worker 1 ++ taskSuffix).toList ≠ (ns.worker 2 ++ taskSuffix).toList := by
      intro eq
      have size := both (Bool.and_eq_true_iff.mp a).1
      have owners := congrArg String.ofList eq
      rw [String.ofList_toList, String.ofList_toList] at owners
      have collision := identified (.worker .instanceRow 1) (.worker .instanceRow 2)
        (by simp [active]; omega) (by simp [active]; omega)
        ⟨rfl, by simp [physical, owners]⟩
      contradiction
    have owner := congrArg (fun row : Line => row[2]?) same
    have discriminate (a b : Item) : signature a = signature b →
        a = b ∨ (a = .first ∧ b = .second) ∨ (a = .second ∧ b = .first) := by
      cases a <;> cases b <;> decide
    rcases discriminate _ _ labels with eq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact eq
    · exact False.elim (diff (Option.some.inj owner))
    · exact False.elim (diff (Option.some.inj owner.symm))

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Entries
