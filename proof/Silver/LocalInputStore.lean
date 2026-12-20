module

public import Silver.LocalInputProgram
public import Silver.IntegerIteration

@[expose] public section

namespace Silver.LocalInput

abbrev Store := Nat → Value

def Value.HasKind (v : Value) (k : Kind) : Prop :=
  v.Valid ∧ (v.kind = k ∨ v.kind = .integer ∧ k = .index)

def Fits (scope : Scope) (store : Store) : Prop :=
  ∀ i k, scope i = some k → (store i).HasKind k

def write (store : Store) (id : Nat) (value : Value) : Store :=
  fun i => if i = id then value else store i

def elaborate (store : Store) : List Declaration → Store
  | [] => store
  | d :: ds => elaborate (write store d.id d.initial) ds

def Program.initial (p : Program) : Store := elaborate (fun _ => .flag false) p.declarations

variable {scope : Scope} {store : Store} {id line count status : Nat} {value : Value} {kind : Kind}

theorem Fits.extend (fits : Fits scope store) (typed : value.HasKind kind) (id : Nat) :
    Fits (bind scope id kind) (write store id value) := by
  intro i k found
  by_cases same : i = id
  · subst i
    simp only [bind, ↓reduceIte, Option.some.injEq] at found
    subst k
    simpa only [write, ↓reduceIte] using typed
  · simp only [bind, same, ↓reduceIte] at found
    simpa only [write, same, ↓reduceIte] using fits i k found

theorem Fits.replace (fits : Fits scope store) (target : scope id = some kind)
    (typed : value.HasKind kind) : Fits scope (write store id value) := by
  have same : bind scope id kind = scope := by
    funext i
    by_cases h : i = id <;> simp [bind, h, target]
  exact same ▸ fits.extend typed id

theorem Fits.restore {after : Store} (fresh : scope id = none)
    (fits : Fits (bind scope id .index) after) (before : Store) :
    Fits scope (write after id (before id)) := by
  intro i k found
  by_cases same : i = id
  · rw [same, fresh] at found
    contradiction
  · simpa only [write, same, ↓reduceIte] using
      fits i k (by simpa only [bind, same, ↓reduceIte] using found)

theorem Fits.initialized {ds : List Declaration} (fits : Fits scope store)
    (valid : DeclarationsValid scope ds) :
    Fits (declarationsScope scope ds) (elaborate store ds) := by
  induction ds generalizing scope store with
  | nil => exact fits
  | cons d ds ih => exact ih (fits.extend (value := d.initial) ⟨valid.2.1, Or.inl rfl⟩ d.id) valid.2.2

theorem Program.Valid.initial {p : Program} (valid : p.Valid) : Fits p.scope p.initial :=
  Fits.initialized (store := fun _ => .flag false) (fun _ _ h => by cases h) valid.initialized

def copyBack (store : Store) (line count status : Nat) (r : ReadResult) : Store :=
  write (write (write store line (.buffer r.line)) count (.integer r.count)) status (.integer r.status)

theorem Targets.copyBack_exact (t : Targets scope line count status) (r : ReadResult) (before : Store) :
    let after := copyBack before line count status r
    after line = .buffer r.line ∧ after count = .integer r.count ∧ after status = .integer r.status ∧
      ∀ i, i ≠ line → i ≠ count → i ≠ status → after i = before i := by
  obtain ⟨lc, ls, cs⟩ := t.apart
  simp only [copyBack, write, lc, ls, cs, ↓reduceIte, true_and]
  intro i a b c
  simp only [a, b, c, ↓reduceIte]

theorem Fits.read {r : ReadResult} (fits : Fits scope store) (t : Targets scope line count status)
    (result : r.Valid) : Fits scope (copyBack store line count status r) := by
  have countBound : r.count ≤ maxSourceLength := Nat.le_trans result.count (by decide : width ≤ maxSourceLength)
  have statusBound : r.status ≤ maxSourceLength := Nat.le_trans result.status (by decide : 6 ≤ maxSourceLength)
  exact ((fits.replace (value := .buffer r.line) t.lineKind ⟨result.buffer, Or.inl rfl⟩).replace (value := .integer r.count) t.countKind
    ⟨countBound, Or.inl rfl⟩).replace (value := .integer r.status) t.statusKind ⟨statusBound, Or.inl rfl⟩

/-- False for equality, true for inequality. Boolean negation uses the
same exclusive-or with a literal flag. -/
def Atom.eval (store : Store) : Atom → Bool
  | .flag id negated => match store id with
    | .flag b => b != negated
    | _ => false
  | .number id unequal value => match store id with
    | .integer n => (n == value) != unequal
    | _ => false
  | .slice id length unequal literal => match store id with
    | .buffer bytes => (StringIndexing.slice bytes 1 1 length == literal) != unequal
    | _ => false

def Atom.checked (store : Store) (a : Atom) : Option Bool :=
  match a with
  | .flag id _ => match store id with
    | .flag _ => some (a.eval store)
    | _ => none
  | .number id _ value => match store id with
    | .integer n => if Integer.InRange n ∧ Integer.InRange value then some (a.eval store) else none
    | _ => none
  | .slice id length _ _ => match store id with
    | .buffer bytes =>
      if StringIndexing.sliceValid 1 bytes.length 1 length ∧ 1 - (length : Int) ≤ Integer.maxValue
      then some (a.eval store) else none
    | _ => none

theorem decimal_range {n : Nat} (bound : n ≤ maxSourceLength) : Integer.InRange n := by
  unfold Integer.InRange Integer.minValue Integer.maxValue
  unfold maxSourceLength at bound
  omega

theorem slice_valid {k : Nat} (bound : k ≤ width) :
    StringIndexing.sliceValid 1 width 1 k ∧ 1 - (k : Int) ≤ Integer.maxValue := by
  unfold StringIndexing.sliceValid Integer.maxValue
  omega

theorem Atom.safe {a : Atom} (valid : a.Valid scope) (fits : Fits scope store) :
    a.checked store = some (a.eval store) := by
  cases a with
  | flag i negated =>
    have typed := (fits i .flag valid).2
    unfold checked
    cases h : store i <;> simp [h, Value.kind] at typed ⊢
  | number i unequal value =>
    obtain ⟨kind, bound⟩ := valid
    have typed : (store i).Valid ∧ (store i).kind = .integer := by
      rcases kind with k | k
      · exact ⟨(fits i _ k).1, (fits i _ k).2.elim id And.left⟩
      · have t := fits i _ k
        rcases t with ⟨ok, same | p⟩
        · cases h : store i <;> simp [h, Value.kind] at same
        · exact ⟨ok, p.1⟩
    cases h : store i with
    | integer n =>
      rw [h] at typed
      have small : n ≤ maxSourceLength := typed.1
      simp only [checked, h, decimal_range small, decimal_range bound, and_self, ↓reduceIte]
    | buffer | flag => simp [h, Value.kind] at typed
  | slice i k unequal literal =>
    have typed := fits i .buffer valid.1
    cases h : store i with
    | buffer bytes =>
      rw [h] at typed
      have len : bytes.length = width := typed.1.1
      simp only [checked, h, len, slice_valid valid.2.2.1, and_self, ↓reduceIte]
    | integer | flag => simp [h, Value.HasKind, Value.kind] at typed

def chain (store : Store) (conjunction : Bool) : List Atom → Bool
  | [] => conjunction
  | a :: rest =>
    if a.eval store = conjunction then chain store conjunction rest else !conjunction

def checkedChain (store : Store) (conjunction : Bool) : List Atom → Option Bool
  | [] => some conjunction
  | a :: rest => do
    let truth ← a.checked store
    if truth = conjunction then checkedChain store conjunction rest else some (!conjunction)

def Condition.eval (store : Store) (c : Condition) : Bool :=
  chain store c.conjunction (c.first :: c.rest)

def Condition.checked (store : Store) (c : Condition) : Option Bool :=
  checkedChain store c.conjunction (c.first :: c.rest)

theorem chain_safe (fits : Fits scope store) {atoms : List Atom}
    (valid : ∀ a ∈ atoms, a.Valid scope) (conjunction : Bool) :
    checkedChain store conjunction atoms = some (chain store conjunction atoms) := by
  induction atoms with
  | nil => rfl
  | cons a rest ih =>
    simp only [chain, checkedChain, Atom.safe (valid a (by simp)) fits, Option.bind_eq_bind, Option.bind_some]
    split
    · exact ih (fun x hit => valid x (List.mem_cons_of_mem _ hit))
    · rfl

theorem Condition.safe {guard : Condition} (valid : guard.Valid scope) (fits : Fits scope store) :
    guard.checked store = some (guard.eval store) := chain_safe fits valid _

end Silver.LocalInput
