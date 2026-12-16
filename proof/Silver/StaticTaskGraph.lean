module

public import Silver.StaticTaskReader

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph

/-- The ALI uses three distinct expanded identifiers per worker site.
The spelling function takes slices of the original pool. The target is
the selected name in the call, also checked against the declared action. -/
structure Names where
  libraryName : String
  singleton : String
  worker : Nat → String
  action : Nat → String
  operation : Nat → String
  entryName : String
  target : Nat → Nat

inductive WorkerName | declaration | operation

def WorkerName.span : WorkerName → Reader.Worker → PackageBindings.NameSpan
  | .declaration => Reader.Worker.declaration
  | .operation => Reader.Worker.operationName

def WorkerName.atIndex (field : WorkerName) (workers : List Reader.Worker) (i : Nat) :=
  ((workers[i-1]?).map field.span).getD {}

def separator := "__"
def actionSuffix := "T__"
def taskSuffix := "TK"
def graphTag := "GG"
def singletonTag := "EK_PROTECTED_INSTANCE"
def defaultPriority := "DEFAULT_PRIO"

def names (spell : PackageBindings.NameSpan → String) (info : PackageBindings.Metadata)
    (workers : List Reader.Worker) : Names :=
  let p := spell ⟨info.nameFirst, info.nameAfter⟩
  let obj := p ++ separator ++ spell info.protectedObject
  { libraryName := p
    singleton := obj
    worker := fun i => p ++ separator ++ spell (WorkerName.declaration.atIndex workers i)
    action := fun i => obj ++ actionSuffix ++ spell (info.routineAt i).specName
    operation := fun i => obj ++ actionSuffix ++ spell (WorkerName.operation.atIndex workers i)
    entryName := obj ++ separator ++ spell (info.routineAt 2).specName
    target := fun i => ((workers[i-1]?).map Reader.Worker.target).getD 0 }

inductive Kind
  | instanceRow | direct | locking
  deriving DecidableEq, Repr

def Kind.tag : Kind → String
  | .instanceRow => "EK_TASK_INSTANCE"
  | .direct => "EK_DIRECT_CALLS"
  | .locking => "EK_LOCKING_CALL"

inductive Operand
  | worker | one | target | objectName
  deriving DecidableEq

def Operand.value (ns : Names) (i : Nat) : Operand → String
  | .worker => ns.worker i
  | .one => "1"
  | .target => ns.operation i
  | .objectName => ns.singleton

/-- The two trailing operands and the test for an existing direct call
are shared by the source reconstruction and the graph interpreter. -/
structure Pattern where
  first : Operand
  second : Operand
  needsCall : Bool

def pattern : Kind → Pattern
  | .instanceRow => ⟨.worker, .one, false⟩
  | .direct => ⟨.one, .target, false⟩
  | .locking => ⟨.objectName, .target, true⟩

inductive Key
  | root | singleton | action (i : Nat) | worker (k : Kind) (i : Nat)
  deriving DecidableEq, Repr

def arguments (ns : Names) (i : Nat) (p : Pattern) : List String :=
  [p.first.value ns i, p.second.value ns i]

def physical (ns : Names) (main : Bool) : Key → List String
  | .root => [graphTag, Kind.direct.tag, if main then "main" else ns.libraryName, "0"]
  | .singleton => [graphTag, singletonTag, ns.singleton, defaultPriority]
  | .action i => [graphTag, Kind.direct.tag, ns.action i, "0"]
  | .worker k i => [graphTag, k.tag, ns.worker i ++ taskSuffix] ++ arguments ns i (pattern k)

def active (main : Bool) (actions workers : Nat) : Key → Bool
  | .root => true
  | .singleton => !main
  | .action i => !main && decide (0 < i ∧ i ≤ actions)
  | .worker _ i => !main && decide (0 < i ∧ i ≤ workers)

/-- Finite support of the Boolean arrays. Entries are set once. There
is no shared bit for two tasks which happen to call the same procedure. -/
abbrev State := List Key

def ordered (s : State) : Key → Bool
  | .worker k i => !(pattern k).needsCall || decide (Key.worker .direct i ∈ s)
  | _ => true

def enter (s : State) (key : Key) : Option State :=
  if key ∉ s ∧ ordered s key then some (key :: s) else none

def slots (n : Nat) := (List.range n).map Nat.succ

def selected (main : Bool) (actions workers : Nat) : List Key :=
  if main then [.root] else
    [.root, .singleton] ++ (slots actions).map Key.action ++
      (slots workers).flatMap fun i =>
        [.worker .instanceRow i, .worker .direct i, .worker .locking i]

theorem slot {i n} : i ∈ slots n ↔ 0 < i ∧ i ≤ n := by
  cases i <;> simp [slots] <;> omega

theorem selected_exact {key main actions workers} :
    key ∈ selected main actions workers ↔ active main actions workers key = true := by
  cases main <;> cases key with
  | worker k i => cases k <;> simp [selected, active, slot]
  | _ => simp [selected, active, slot]

/-- Four fields select the empty direct sets, five select worker rows.
Within a shape the native loop stops at the first matching owner, before
checking either trailing operand. -/
abbrev sameOwner (candidate row : List String) : Prop :=
  candidate.length = row.length ∧ candidate.take 3 = row.take 3

def resolve (ns : Names) (main : Bool) (actions workers : Nat)
    (row : List String) : Option Key :=
  (selected main actions workers).find? fun key =>
    decide (sameOwner (physical ns main key) row)

def consume (ns : Names) (main : Bool) (actions workers : Nat)
    (s : State) (row : List String) : Option State := do
  let key ← resolve ns main actions workers row
  if row != physical ns main key then none else enter s key

def covered (main : Bool) (actions workers : Nat) (s : State) : Bool :=
  (selected main actions workers).all fun k => decide (k ∈ s)

variable {ns : Names} {main : Bool} {actions workers : Nat} {s t : State}
  {row : List String} {rows : List (List String)}

theorem consume_exact (ok : consume ns main actions workers s row = some t) :
    ∃ k, t = k :: s ∧ k ∉ s ∧ ordered s k = true ∧ active main actions workers k = true ∧
      row = physical ns main k := by
  unfold consume at ok
  cases found : resolve ns main actions workers row with
  | none => simp [found] at ok
  | some key =>
    have mem : key ∈ selected main actions workers := List.mem_of_find?_eq_some found
    simp only [found, Option.bind_eq_bind, Option.bind_some] at ok
    by_cases same : row = physical ns main key
    · simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, enter] at ok
      split at ok
      · rename_i good
        exact ⟨key, (Option.some.inj ok).symm, good.1, good.2, selected_exact.mp mem, same⟩
      · contradiction
    · simp [same] at ok

/-- This is independent of the order between different owners. Within a
worker the producer must register the call before its corresponding lock. -/
theorem scan_exact (ok : rows.foldlM (consume ns main actions workers) s = some t)
    (unique : s.Nodup) :
    t.Nodup ∧ ∀ k ∈ t, k ∈ s ∨
      (active main actions workers k = true ∧ physical ns main k ∈ rows) := by
  induction rows generalizing s with
  | nil =>
    have same : s = t := by simpa using ok
    subst t
    exact ⟨unique, fun _ mem => .inl mem⟩
  | cons first rest ih =>
    rw [List.foldlM_cons] at ok
    cases step : consume ns main actions workers s first with
    | none => simp [step] at ok
    | some after =>
      obtain ⟨key, rfl, fresh, _, bound, actual⟩ := consume_exact step
      obtain ⟨nodup, seen⟩ := ih (by simpa [step] using ok) (List.nodup_cons.mpr ⟨fresh, unique⟩)
      refine ⟨nodup, fun k mem => ?_⟩
      rcases seen k mem with prior | ⟨valid, later⟩
      · rcases List.mem_cons.mp prior with rfl | old
        · exact .inr ⟨bound, List.mem_cons.mpr (.inl actual.symm)⟩
        · exact .inl old
      · exact .inr ⟨valid, List.mem_cons.mpr (.inr later)⟩

/-- Covered checks all native array slots, including those beyond either
count. No transition from clear storage can write an inactive slot. -/
theorem covered_exact (ok : rows.foldlM (consume ns main actions workers) [] = some t) :
    covered main actions workers t = true ↔
      ∀ k, k ∈ t ↔ active main actions workers k = true := by
  constructor
  · intro full k
    constructor
    · intro mem
      exact (((scan_exact ok (by simp)).2 k mem).resolve_left (by simp)).1
    · intro enabled
      exact of_decide_eq_true (List.all_eq_true.mp full k (selected_exact.mpr enabled))
  · intro checks
    exact List.all_eq_true.mpr fun k mem => decide_eq_true ((checks k).mpr (selected_exact.mp mem))

theorem required (ok : rows.foldlM (consume ns main actions workers) [] = some t)
    (full : covered main actions workers t = true) (key : Key)
    (inScope : active main actions workers key = true) :
    t.count key = 1 ∧ physical ns main key ∈ rows := by
  have present := of_decide_eq_true (List.all_eq_true.mp full key (selected_exact.mpr inScope))
  have audited := scan_exact ok (by simp)
  exact ⟨List.nodup_iff_count_of_mem.mp audited.1 _ present,
    ((audited.2 key present).resolve_left (by simp)).2⟩

theorem worker_rows (ok : rows.foldlM (consume ns false actions workers) [] = some t)
    (full : covered false actions workers t = true) (i : Fin workers) :
    ["GG", "EK_TASK_INSTANCE", ns.worker (i.val + 1) ++ "TK", ns.worker (i.val + 1), "1"] ∈ rows ∧
    ["GG", "EK_DIRECT_CALLS", ns.worker (i.val + 1) ++ "TK", "1", ns.operation (i.val + 1)] ∈ rows ∧
    ["GG", "EK_LOCKING_CALL", ns.worker (i.val + 1) ++ "TK", ns.singleton, ns.operation (i.val + 1)] ∈ rows :=
  ⟨(required ok full (.worker .instanceRow (i.val+1)) (by simp [active]; omega)).2,
   (required ok full (.worker .direct (i.val+1)) (by simp [active]; omega)).2,
   (required ok full (.worker .locking (i.val+1)) (by simp [active]; omega)).2⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Graph

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph

/-- Distinct keys have distinguishable producer tags and expanded names.
The names need only be injective within a row category. -/
def Distinct (ns : Names) (m : Bool) (a n : Nat) : Prop :=
  ∀ x y, active m a n x = true → active m a n y = true →
    sameOwner (physical ns m x) (physical ns m y) → x = y

variable {ns : Names} {m : Bool} {a n : Nat}

private theorem choose (distinct : Distinct ns m a n) {k}
    (valid : active m a n k = true) :
    resolve ns m a n (physical ns m k) = some k := by
  unfold resolve
  generalize h : selected m a n = xs
  have present : k ∈ xs := h ▸ selected_exact.mpr valid
  have all : ∀ j ∈ xs, active m a n j = true := by
    rw [← h]
    exact fun _ member => selected_exact.mp member
  clear h
  induction xs with
  | nil => contradiction
  | cons j rest ih =>
    by_cases matchKey : sameOwner (physical ns m j) (physical ns m k)
    · have same := distinct j k (all _ (by simp)) valid matchKey
      subst j
      simp [sameOwner]
    · have other : k ≠ j := by rintro rfl; exact matchKey ⟨rfl, rfl⟩
      have later := ih (List.mem_of_ne_of_mem other present)
        (fun i mem => all i (List.mem_cons_of_mem _ mem))
      simpa [matchKey] using later

/-- The producer may interleave different callers freely. This relation
only fixes the order of a locking row relative to its direct-call row. -/
inductive Emitted (m : Bool) (a n : Nat) : State → List Key → Prop
  | done (s : State) : (∀ k, active m a n k = true → k ∈ s) → Emitted m a n s []
  | next {s k tail} : active m a n k = true → k ∉ s →
      (∀ i, k = .worker .locking i → Key.worker .direct i ∈ s) →
      Emitted m a n (k :: s) tail → Emitted m a n s (k :: tail)

theorem emitted_ok {s ks} (unique : Distinct ns m a n) (written : Emitted m a n s ks) :
    ∃ t, (ks.map (physical ns m)).foldlM (consume ns m a n) s = some t ∧
      covered m a n t = true := by
  induction written with
  | done s all =>
    exact ⟨s, rfl, List.all_eq_true.mpr fun k mem =>
      decide_eq_true (all k (selected_exact.mp mem))⟩
  | @next s k tail valid fresh before _ ih =>
    obtain ⟨t, rest, full⟩ := ih
    have prior : ordered s k = true := by
      cases k with
      | worker kind i =>
        cases kind with
        | locking => exact decide_eq_true (before i rfl)
        | _ => rfl
      | _ => rfl
    have first : consume ns m a n s (physical ns m k) = some (k :: s) := by
      simp [consume, choose unique valid, enter, fresh, prior]
    exact ⟨t, by simp only [List.map_cons, List.foldlM_cons, first]; exact rest, full⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Graph
