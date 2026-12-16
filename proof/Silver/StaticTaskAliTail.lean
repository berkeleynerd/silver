module

public import Silver.ProtectedAliNativeResolve
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph.Entries
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)
open Ali.Native (Fragment capture matchBytes quote)
open Why (Word)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def marker := "ENTRY_CALLS".toList
def zero : Bytes := ['0']
def one : Bytes := ['1']

/-- A suffix of these four states remains after capturing the count
and optional target. The empty suffix is Done. -/
structure Guard where
  label : Bytes
  value : Bytes

def trailer : List Guard :=
  [⟨"Need_Suspends".toList, "SUSPENDS_ON".toList⟩,
   ⟨"Need_Zero".toList, zero⟩,
   ⟨"Need_Accesses".toList, "UNSYNCH_ACCESSES".toList⟩,
   ⟨"Need_Last".toList, zero⟩]

def Guard.render (g : Guard) (next : Bytes) :=
  driver_chars% "         when " ++ g.label ++ driver_chars% " =>\n            Tail.Step := (if Matches (Item, " ++
    quote g.value ++ driver_chars% ") then " ++ next ++ driver_chars% " else Invalid);\n"

def renderGuards : List Guard → Bytes
  | [] => []
  | g :: gs => g.render ((gs.head?.map Guard.label).getD "Done".toList) ++ renderGuards gs

/-- The summands keep just the live fields of Globals_Tail. Need_Kind
reads neither stale buffer, and the zero-count branch never reads Target. -/
inductive Tail
  | needKind
  | find (entity : Word)
  | count (entity : Word)
  | target (entity : Word)
  | check (entity : Word) (target : Option Word) (todo : List Guard)
  | invalid

def tailWord : Fragment (Tail → Word → Tail) :=
  ⟨driver_chars% r###"case Tail.Step is
         when Need_Kind =>
            Tail.Entity := Item;
            Tail.Step := Find_Calls;
         when Find_Calls =>
            if Matches (Item, "### ++ quote marker ++ driver_chars% r###") then Tail.Step := Need_Count; end if;
         when Need_Count =>
            Tail.One := Matches (Item, "### ++ quote one ++ driver_chars% r###");
            Tail.Step := (if Tail.One then Need_Target
                          elsif Matches (Item, "### ++ quote zero ++ driver_chars% r###") then Need_Suspends else Invalid);
         when Need_Target =>
            Tail.Target := Item;
            Tail.Step := Need_Suspends;
"### ++ renderGuards trailer ++ driver_chars% r###"         when Done | Invalid =>
            Tail.Step := Invalid;
      end case;"###,
   fun state item =>
     match state with
     | .needKind => .find item
     | .find k => if matchBytes item marker then .count k else .find k
     | .count k =>
       if matchBytes item one then .target k
       else if matchBytes item zero then .check k none trailer else .invalid
     | .target k => .check k (some item) trailer
     | .check k name (g :: gs) =>
       if matchBytes item g.value then .check k name gs else .invalid
     | .check _ _ [] | .invalid => .invalid⟩

def feed (s : Tail) (field : Bytes) := tailWord.run s (capture field)
def progress (fields : Line) := (fields.drop 5).foldl feed .needKind

def sameTarget : Option Word → Option Bytes → Bool
  | none, none => true
  | some item, some expected => matchBytes item expected
  | _, _ => false

def done (entity : Bytes) (target : Option Bytes) : Tail → Bool
  | .check k name [] => matchBytes k entity && sameTarget name target
  | _ => false

def operands : Option Bytes → Line
  | none => [zero]
  | some target => [one, target]

def room (target : Option Bytes) := ∀ w ∈ target, w.length ≤ Ali.maxWord

def EndsWith (target : Option Bytes) (words : Line) : Prop :=
  ∃ middle, marker ∉ middle ∧ words = middle ++ marker :: (operands target ++ trailer.map Guard.value)

variable {entity : Bytes} {target : Option Bytes} {item : Word} {name : Option Word}

theorem literal_match {value : Bytes} (small : value.length ≤ Ali.maxWord) (w : Bytes) :
    matchBytes (capture w) value = true ↔ w = value := by
  rw [Ali.Native.match_capture, Ali.matchesWord, decide_eq_true_eq]
  exact ⟨And.right, fun eq => ⟨eq.symm ▸ small, eq⟩⟩

private theorem invalid (ws : Line) :
    done entity target (ws.foldl feed .invalid) = false := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem guards {gs : List Guard} (small : ∀ g ∈ gs, g.value.length ≤ Ali.maxWord)
    (ws : Line) :
    done entity target (ws.foldl feed (.check item name gs)) = true ↔
      matchBytes item entity = true ∧ sameTarget name target = true ∧ ws = gs.map Guard.value := by
  induction gs generalizing ws with
  | nil =>
    cases ws with
    | nil => simp only [List.foldl_nil, done, Bool.and_eq_true, List.map_nil, and_true]
    | cons w ws =>
      change done entity target (ws.foldl feed .invalid) = true ↔ _
      simp [invalid]
  | cons g gs ih =>
    cases ws with
    | nil => simp [done]
    | cons w ws =>
      change done entity target (ws.foldl feed
        (if matchBytes (capture w) g.value then .check item name gs else .invalid)) = true ↔ _
      simp only [literal_match (small g (.head _))]
      by_cases hit : w = g.value
      · rw [ite_eq_left hit, ih (fun x h => small _ (.tail _ h))]
        simp [hit]
      · simp [hit, invalid]

private theorem fixed (ws : Line) :
    done entity target (ws.foldl feed (.check item name trailer)) = true ↔
      matchBytes item entity = true ∧ sameTarget name target = true ∧ ws = trailer.map Guard.value := by
  apply guards
  simp only [trailer, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl | rfl) <;> decide

private theorem after_one (ws : Line) :
    done entity target (ws.foldl feed (.target item)) = true ↔
      matchBytes item entity = true ∧ room target ∧
        one :: ws = operands target ++ trailer.map Guard.value := by
  cases ws with
  | nil =>
    cases target <;> simp [done, operands, one, zero]
  | cons w ws =>
    change done entity target (ws.foldl feed (.check item (some (capture w)) trailer)) = true ↔ _
    rw [fixed]
    cases target with
    | none => simp [sameTarget, operands, one, zero]
    | some value =>
      simp only [sameTarget, Ali.Native.match_capture, Ali.matchesWord, decide_eq_true_eq,
        room, Option.mem_def, Option.some.injEq, forall_eq', operands, List.cons_append,
        List.nil_append, List.cons.injEq, true_and]
      by_cases h : w = value <;> simp [h]

private theorem count (ws : Line) :
    done entity target (ws.foldl feed (.count item)) = true ↔
      matchBytes item entity = true ∧ room target ∧ ws = operands target ++ trailer.map Guard.value := by
  cases ws with
  | nil => cases target <;> simp [done, operands]
  | cons w ws =>
    change done entity target (ws.foldl feed
      (if matchBytes (capture w) one then .target item
       else if matchBytes (capture w) zero then .check item none trailer else .invalid)) = true ↔ _
    simp only [literal_match (value := one) (by decide), literal_match (value := zero) (by decide)]
    split
    · subst w; exact after_one ws
    · rename_i notOne
      split
      · subst w
        rw [fixed]
        cases target <;> simp [sameTarget, operands, room, one, zero]
      · rename_i notZero
        cases target <;> simp [operands, notOne, notZero, invalid]

private theorem ends_cons (w : Bytes) (ws : Line) :
    EndsWith target (w :: ws) ↔
      if w = marker then ws = operands target ++ trailer.map Guard.value else EndsWith target ws := by
  constructor
  · rintro ⟨middle, free, eq⟩
    cases middle with
    | nil =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      exact (ite_eq_left rfl).symm ▸ tail
    | cons a rest =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      simp only [List.mem_cons, not_or] at free
      rw [ite_eq_right (Ne.symm free.1)]
      exact ⟨rest, free.2, tail⟩
  · split
    · intro tail
      subst w
      exact ⟨[], by simp, by simp [tail]⟩
    · rename_i different
      rintro ⟨middle, free, tail⟩
      exact ⟨w :: middle, by simp [Ne.symm different, free], by simp [tail]⟩

private theorem search (ws : Line) :
    done entity target (ws.foldl feed (.find item)) = true ↔
      matchBytes item entity = true ∧ room target ∧ EndsWith target ws := by
  induction ws with
  | nil => simp [done, EndsWith]
  | cons w ws ih =>
    change done entity target (ws.foldl feed
      (if matchBytes (capture w) marker then .count item else .find item)) = true ↔ _
    simp only [literal_match (value := marker) (by decide), ends_cons]
    split
    · exact count ws
    · exact ih

/-- Exact language of Tail_Word on arbitrary producer fields, including
overlong words, truncated sets, extra operands and duplicate markers. -/
theorem tail_exact (k : Bytes) (ws : Line) :
    done entity target ((k :: ws).foldl feed .needKind) = true ↔
      (k.length ≤ Ali.maxWord ∧ k = entity) ∧ room target ∧ EndsWith target ws := by
  change done entity target (ws.foldl feed (.find (capture k))) = true ↔ _
  rw [search, Ali.Native.match_capture, Ali.matchesWord, decide_eq_true_eq]

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Entries
