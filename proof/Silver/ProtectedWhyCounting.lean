module

public import Silver.ProtectedWhyScope

@[expose] public section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why

structure Tally where
  goals : Nat := 0
  invalid : Bool := false
  deriving Inhabited

def Tally.add (a b : Tally) : Tally :=
  ⟨min 2 (a.goals + b.goals), a.invalid || b.invalid⟩

structure Labels where
  seen : Bool := false
  tally : Tally := {}
  deriving Inhabited

def Labels.takeWord (owner : Owner) (location : Location) (s : Labels) (word : Word) : Labels :=
  if word.matchesText (Tag.text .annotation) then {s with seen := true}
  else match classify owner location word with
    | none => s
    | some correct => {s with tally := s.tally.add ⟨1, !correct⟩}

structure Result where
  found : Bool := false
  failed : Bool := false
  deriving Inhabited

def Result.commit (s : Result) (t : Tally) : Result :=
  if t.goals = 0 then {s with failed := s.failed || t.invalid}
  else ⟨true, s.failed || t.invalid || s.found || decide (t.goals > 1)⟩

structure Count where
  result : Result := {}
  theory : Tally := {}
  location : Location := default
  labels : Labels := {}
  deriving Inhabited

def count (owner : Owner) (s : Count) : Notice → Count
  | .beginTheory => {s with theory := {}}
  | .endTheory main => if main then {s with result := s.result.commit s.theory} else s
  | .beginLabels loc => {s with location := loc, labels := {}}
  | .label word => {s with labels := s.labels.takeWord owner s.location word}
  | .endLabels => if s.labels.seen then {s with theory := s.theory.add s.labels.tally} else s
  | .malformed => {s with result := {s.result with failed := true}}

/-- A label list can be presented in any order. An annotation outside
this list does not turn a registration into a verification condition. -/
structure Group where
  location : Location
  words : List Word

def Group.events (group : Group) : List Notice :=
  [.beginLabels group.location] ++ group.words.map Notice.label ++ [.endLabels]

def annotated (words : List Word) := words.any (·.matchesText (Tag.text .annotation))

def registered (words : List Word) := words.filter (fun w => (afterKind w.data).isSome)

def Group.issued (group : Group) : Nat :=
  if annotated group.words then (registered group.words).length else 0

def Group.Genuine (owner : Owner) (group : Group) : Prop :=
  annotated group.words = true → ∀ word ∈ group.words, ∀ suffix, afterKind word.data = some suffix →
    Located owner group.location word suffix

private theorem seen (owner loc words s) :
    (List.foldl (Labels.takeWord owner loc) s words).seen = (s.seen || annotated words) := by
  induction words generalizing s with
  | nil => simp [annotated]
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    have shape : (Labels.takeWord owner loc s w).seen = (s.seen || w.matchesText (Tag.text .annotation)) := by
      unfold Labels.takeWord
      split <;> rename_i eq
      · simp [eq]
      · split <;> simp [eq]
    simp only [shape, annotated, List.any_cons, Bool.or_assoc]

private theorem labels (owner loc words) (genuine : ∀ w ∈ words, ∀ suffix, afterKind w.data = some suffix →
    Located owner loc w suffix) (s : Labels) (bounded : s.tally.goals ≤ 2) :
    (List.foldl (Labels.takeWord owner loc) s words).tally =
      ⟨min 2 (s.tally.goals + (registered words).length), s.tally.invalid⟩ := by
  induction words generalizing s with
  | nil =>
    simp [registered, Nat.min_eq_right bounded]
  | cons w ws ih =>
    have tail := fun v member => genuine v (List.mem_cons_of_mem w member)
    cases h : afterKind w.data with
    | none =>
      have missing : classify owner loc w = none := by simp [classify, h]
      have same : (Labels.takeWord owner loc s w).tally = s.tally := by
        unfold Labels.takeWord
        split <;> simp [missing]
      rw [List.foldl_cons, ih tail _ (by rw [same]; exact bounded), same]
      simp [registered, h]
    | some suffix =>
      have valid := located h (genuine w List.mem_cons_self _ h)
      have distinct : w.matchesText (Tag.text .annotation) = false := by
        cases bad : w.matchesText (Tag.text .annotation) with
        | false => rfl
        | true =>
          simp only [Word.matchesText, Bool.and_eq_true, beq_iff_eq] at bad
          rw [bad.2, show afterKind (ImageModel.JSON.ascii (Tag.text .annotation)) = none by decide] at h
          contradiction
      have next : (Labels.takeWord owner loc s w).tally =
          ⟨min 2 (s.tally.goals + 1), s.tally.invalid⟩ := by
        simp [Labels.takeWord, valid, distinct, Tally.add]
      rw [List.foldl_cons, ih tail _ (by rw [next]; exact Nat.min_le_left ..), next]
      simp only [registered, List.filter_cons, h, Option.isSome_some, ↓reduceIte, List.length_cons]
      congr 1
      omega

private theorem words_fold (owner : Owner) (s : Count) (words : List Word) :
    (words.map Notice.label).foldl (count owner) s =
      {s with labels := words.foldl (Labels.takeWord owner s.location) s.labels} := by
  induction words generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons, ih, count]

theorem Group.fold (owner : Owner) (g : Group) (s : Count) :
    let last := g.events.foldl (count owner) s
    last.result = s.result ∧
    (g.Genuine owner → s.theory.goals ≤ 2 →
      last.theory = ⟨min 2 (s.theory.goals + g.issued), s.theory.invalid⟩) := by
  simp only [events, List.foldl_append, List.foldl_cons, List.foldl_nil, words_fold, count, seen]
  cases present : annotated g.words with
  | false =>
    simp [issued, present]
    intro _ bound
    rw [Nat.min_eq_right bound]
  | true =>
    simp only [Bool.false_or, ↓reduceIte, true_and, issued, present]
    intro valid _
    rw [labels owner g.location g.words (valid present) {} (by decide)]
    simp only [Tally.add, Nat.zero_add, Bool.or_false]
    congr 1
    omega

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
