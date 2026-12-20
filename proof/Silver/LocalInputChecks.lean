module

public import Silver.LocalInputStore
public import Silver.PredicateChecks

@[expose] public section

namespace Silver.LocalInput

abbrev Checks := List Predicate.Check
def Fragment (checks : Checks) : Prop := ∀ c ∈ checks, c.InFragment

theorem fragment_append {a b : Checks} (first : Fragment a) (second : Fragment b) : Fragment (a ++ b) := by
  intro c found
  exact (List.mem_append.mp found).elim (first c) (second c)

def decimalCheck (n : Nat) : Predicate.Check := .path (.scalar (.range (.singleton n)))

def literalCheck (n : Nat) : Predicate.Check := .declaration (.range ⟨n, 0⟩)

def lengthCheck (actual target : Nat) : Predicate.Check := .path (.scalar (.arrayLength actual target))

def sliceCheck (k : Nat) : Predicate.Check :=
  .path (.scalar (.stringSlice 1 width (.singleton 1) (.singleton k)))

theorem decimal_fragment {n : Nat} (bound : n ≤ maxSourceLength) : (decimalCheck n).InFragment := by
  have typed := decimal_range bound
  have bounded : (Integer.Interval.singleton n).Bounded := ⟨typed, typed⟩
  change (Integer.checked (.singleton n)).safe = true
  unfold Integer.checked
  split <;> rfl

theorem literal_fragment {n : Nat} (bound : n ≤ maxSourceLength) : (literalCheck n).InFragment :=
  ⟨⟨maxSourceLength, maxSourceLength⟩, by simp [Compose.uniformRangeObligations], bound, Nat.zero_le _⟩

theorem length_fragment {n m : Nat} (equal : n = m) : (lengthCheck n m).InFragment :=
  decide_eq_true equal

theorem slice_fragment {k : Nat} (bound : k ≤ width) : (sliceCheck k).InFragment :=
  StringIndexing.sliceCheck_singletons (slice_valid bound).1 (slice_valid bound).2

def Declaration.checks (d : Declaration) : Checks :=
  match d.initial with
  | .buffer bytes => [literalCheck bytes.length, lengthCheck bytes.length width]
  | .integer n => [.scalarDeclaration (.range (.singleton n))]
  | .flag _ => []

theorem Declaration.fragment {d : Declaration} (valid : d.initial.Valid) : Fragment d.checks := by
  cases h : d.initial with
  | buffer bytes =>
    rw [h] at valid
    have size : bytes.length = width := valid.1
    have small := Nat.le_trans (Nat.le_of_eq size) (by decide : width ≤ maxSourceLength)
    simp only [checks, h, Fragment, List.mem_cons, List.not_mem_nil, or_false]
    intro c present
    rcases present with rfl | rfl
    · exact literal_fragment small
    · exact length_fragment size
  | integer n =>
    rw [h] at valid
    intro c present
    simp only [checks, h, List.mem_singleton] at present
    subst c
    exact decimal_fragment (n := n) valid
  | flag => simp [checks, h, Fragment]

theorem declarations_fragment {scope : Scope} {ds : List Declaration} (valid : DeclarationsValid scope ds) :
    Fragment (ds.flatMap Declaration.checks) := by
  induction ds generalizing scope with
  | nil => simp [Fragment]
  | cons d ds ih =>
    rw [List.flatMap_cons]
    exact fragment_append (Declaration.fragment valid.2.1) (ih valid.2.2)

def Atom.checks : Atom → Checks
  | .flag .. => []
  | .number _ _ n => [decimalCheck n]
  | .slice _ k _ literal =>
      [decimalCheck 1, decimalCheck k, sliceCheck k, literalCheck literal.length, lengthCheck k literal.length]

theorem Atom.fragment {scope : Scope} {a : Atom} (valid : a.Valid scope) : Fragment a.checks := by
  cases a with
  | flag => simp [checks, Fragment]
  | number i unequal n =>
    intro c present
    simp only [checks, List.mem_singleton] at present
    subst c
    exact decimal_fragment valid.2
  | slice i k unequal literal =>
    obtain ⟨_, _, widthBound, length, _⟩ := valid
    have small := Nat.le_trans widthBound (by decide : width ≤ maxSourceLength)
    intro c present
    simp only [checks, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl
    · exact decimal_fragment (by decide)
    · exact decimal_fragment small
    · exact slice_fragment widthBound
    · exact literal_fragment (length.symm ▸ small)
    · exact length_fragment length.symm

def Condition.checks (c : Condition) : Checks := (c.first :: c.rest).flatMap Atom.checks

theorem Condition.fragment {scope : Scope} {guard : Condition} (valid : guard.Valid scope) :
    Fragment guard.checks := by
  intro c present
  obtain ⟨a, member, found⟩ := List.mem_flatMap.mp present
  exact Atom.fragment (valid a member) c found

/-- Constrained buffer copy-back and both scalar copy-back ranges are
independent of command status and of the contents of the destination slots. -/
def readChecks : Checks :=
  [lengthCheck width width, .path (.scalar (.within ⟨0, width⟩ .full)),
    .path (.scalar (.within ⟨0, 6⟩ .full))]

theorem read_fragment : Fragment readChecks := by
  intro c present
  simp only [readChecks, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl <;>
    simp only [lengthCheck, Predicate.Check.InFragment, Predicate.Obligation.discharge] <;> decide

/-- Both alternatives, skipped short-circuit operands and empty loop bodies
contribute to the inventory independently of any concrete execution. -/
def Block.checks : Block → Checks
  | .done => []
  | .skip rest | .assign _ _ rest => rest.checks
  | .read _ _ _ rest => readChecks ++ rest.checks
  | .putLine bytes rest => literalCheck bytes.length :: rest.checks
  | .choice guard yes no rest => guard.checks ++ yes.checks ++ no.checks ++ rest.checks
  | .loop _ lower upper body rest =>
      [decimalCheck lower, decimalCheck upper] ++ body.checks ++ rest.checks

theorem Block.fragment {scope : Scope} {code : Block} (valid : code.Valid scope) :
    Fragment code.checks := by
  induction code generalizing scope with
  | done => simp [checks, Fragment]
  | skip _ ih => exact ih valid
  | assign _ _ _ ih => exact ih valid.2
  | read _ _ _ _ ih => exact fragment_append read_fragment (ih valid.2)
  | putLine bytes rest ih =>
    intro c present
    rcases List.mem_cons.mp present with rfl | tail
    · exact literal_fragment valid.1.1
    · exact ih valid.2 c tail
  | choice _ _ _ _ y n r =>
    obtain ⟨test, yes, no, tail⟩ := valid
    exact fragment_append (fragment_append (fragment_append (Condition.fragment test) (y yes)) (n no)) (r tail)
  | loop _ _ _ _ _ inside tail =>
    obtain ⟨_, lower, upper, body, rest⟩ := valid
    apply fragment_append _ (tail rest)
    apply fragment_append _ (inside body)
    intro c present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact decimal_fragment lower
    · exact decimal_fragment upper

def Program.checks (p : Program) : Checks := p.declarations.flatMap Declaration.checks ++ p.body.checks

theorem Program.fragment {p : Program} (valid : p.Valid) : Fragment p.checks :=
  fragment_append (declarations_fragment valid.initialized) (Block.fragment valid.body)

def obligations (checks : Checks) := checks.map Predicate.Check.toObligation

theorem Fragment.automatic {checks : Checks} (bounded : Fragment checks) :
    (∀ check ∈ checks, check.Valid) ∧ Semantics.discharge (obligations checks) = true ∧
    ∃ steps, steps ≤ (obligations checks).length + 1 ∧ Semantics.DischargeSteps (obligations checks) true steps := by
  have discharged : Semantics.discharge (obligations checks) = true := by
    apply (Semantics.discharge_iff _).mpr
    intro check member
    obtain ⟨schema, present, rfl⟩ := List.mem_map.mp member
    exact Predicate.Check.fragment_discharge (bounded schema present)
  have steps := Semantics.discharge_terminates (obligations checks)
  rw [discharged] at steps
  exact ⟨fun c hit => Predicate.Check.fragment_valid (bounded c hit), discharged, steps⟩

theorem Program.generated_fragment {p : Program} (valid : p.Valid) {generated : Checks}
    (faithful : ∀ check ∈ generated, ∃ schema ∈ p.checks, check.Refines schema) :
    Fragment generated := by
  intro check present
  obtain ⟨schema, included, refines⟩ := faithful check present
  exact Predicate.Check.fragment_of_refines refines (Program.fragment valid schema included)

end Silver.LocalInput
