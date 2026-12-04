module

public import Silver.ScalarInitializerPackageFlags
public import Silver.ApplicationPackageObjectFrameOrder

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageSeed
open Packages PackageFlags ApplicationPackageFrameLayout

/-- Read an analysis flag by its persistent address. The source row's
defining byte survives native slot compaction. -/
def lookup (address : α → Address) (field : α → Bool) (fallback : Address → Bool) :
    List α → Address → Bool
  | [], target => fallback target
  | head :: rest, target =>
    if address head = target then field head else lookup address field fallback rest target

private theorem member_lookup (key : α → Nat) (address : α → Address) (field : α → Bool)
    (fallback : Address → Bool) (identities : ∀ a b, address a = address b → key a = key b)
    {rows : List α} (ordered : rows.Pairwise (fun a b => key a < key b)) {row : α} (member : row ∈ rows) :
    lookup address field fallback rows (address row) = field row := by
  induction rows with
  | nil => cases member
  | cons head rest ih =>
    obtain ⟨earlier, tail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp member with rfl | kept
    · simp only [lookup, ↓reduceIte]
    · have apart : address head ≠ address row :=
        fun same => Nat.ne_of_lt (earlier row kept) (identities head row same)
      rw [lookup, ite_eq_right apart]
      exact ih tail kept

private theorem absent_lookup (address : α → Address) (field : α → Bool) (fallback : Address → Bool)
    {rows : List α} {target : Address} (absent : ∀ r ∈ rows, address r ≠ target) :
    lookup address field fallback rows target = fallback target := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    rw [lookup, ite_eq_right (absent head List.mem_cons_self)]
    exact ih (fun row member => absent row (List.mem_cons_of_mem _ member))

/-- Start from the original specification's constant flags, including
constants hidden by a formal. The reached Routine_Frame takes precedence for
visible constants, widened private state and installed input-bearing formals. -/
def flag (info : PackageBindings.Metadata) (kind : FunctionBindings.ScalarKind) (ref : α → Row)
    (field : α → Bool) (specLength : Nat) (exports visible : List α) : Address → Bool :=
  lookup (fun r => rowAddress info kind (ref r)) field (fun target => match target with
    | .global _ => false
    | .local i => decide (i ≤ specLength) &&
        lookup (fun r => .local (ref r).first) field (fun _ => false) exports (.local i)) visible

theorem flag_rows (info : PackageBindings.Metadata) (kind : FunctionBindings.ScalarKind) (ref : α → Row)
    (field : α → Bool) (specLength : Nat) (exports visible : List α)
    (order : (visible.map ref).Pairwise (fun a b => a.first < b.first)) :
    let flags := flag info kind ref field specLength exports visible
    Rows info kind ref field (fun i => flags (.global i)) (fun i => flags (.local i)) visible := by
  dsimp only
  intro row member
  rw [List.pairwise_map] at order
  have found : flag info kind ref field specLength exports visible (rowAddress info kind (ref row)) = field row :=
    member_lookup (fun r => (ref r).first) (fun r => rowAddress info kind (ref r)) field _
      (fun _ _ same => rowAddress_equal_first same) order member
  change (match rowAddress info kind (ref row) with
    | .global i => flag info kind ref field specLength exports visible (.global i)
    | .local i => flag info kind ref field specLength exports visible (.local i)) = field row
  cases address : rowAddress info kind (ref row) <;> simpa only [address] using found

/-- A specification constant hidden in the entry table keeps the flag
recorded on its own original declaration, including nonstatic singletons. -/
theorem hidden_flag (info : PackageBindings.Metadata) (kind : FunctionBindings.ScalarKind) (ref : α → Row)
    (field : α → Bool) (specLength : Nat) (exports visible : List α) {row : α}
    (order : (exports.map ref).Pairwise (fun a b => a.first < b.first)) (member : row ∈ exports)
    (within : (ref row).first ≤ specLength)
    (absent : ∀ r ∈ visible, rowAddress info kind (ref r) ≠ .local (ref row).first) :
    flag info kind ref field specLength exports visible (.local (ref row).first) = field row := by
  rw [flag, absent_lookup _ _ _ absent]
  simp only [within, decide_true, Bool.true_and]
  rw [List.pairwise_map] at order
  exact member_lookup _ _ _ _ (fun _ _ same => Address.local.inj same) order member

theorem flag_clear (info : PackageBindings.Metadata) (kind : FunctionBindings.ScalarKind) (ref : α → Row)
    (field : α → Bool) (specLength : Nat) (exports visible : List α) {cursor : Nat}
    (separated : specLength < cursor) (before : ∀ r ∈ visible, (ref r).first < cursor) {i : Nat} (later : cursor ≤ i) :
    flag info kind ref field specLength exports visible (.local i) = false := by
  have absent (r : α) (member : r ∈ visible) : rowAddress info kind (ref r) ≠ .local i := by
    unfold rowAddress
    cases stateIndex info kind (ref r) with
    | some => exact Address.noConfusion
    | none => exact fun eq => Nat.ne_of_lt (Nat.lt_of_lt_of_le (before r member) later) (Address.local.inj eq)
  unfold flag
  rw [absent_lookup _ _ _ absent]
  simp only [Nat.not_le.mpr (Nat.lt_of_lt_of_le separated later), decide_false, Bool.false_and]

end Silver.ScalarFunctions.Initializers.PackageSeed
