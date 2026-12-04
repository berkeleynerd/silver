module

public import Silver.ScalarCallableVisibility
public import Silver.ApplicationPackageCallsModel
public import Silver.PredicateAssociationBounds
public import Silver.ProcedureNameIdentity

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open PackageBindings

def sourceSignature (catalog : Visibility.Catalog) : Callee → FunctionBindings.Signature
  | .localFunction id => FunctionBindings.signature catalog.locals id
  | .packageFunction id =>
    let item := catalog.library.routineAt id
    ⟨item.specName.first, item.specName.after, item.formalFirst, item.count, item.resultKind, item.resultBounds⟩

def inputLimit (catalog : Visibility.Catalog) : Callee → Nat
  | .localFunction _ => catalog.locals.parameters.length
  | .packageFunction _ => catalog.library.parameters.length

def sourceFormal (catalog : Visibility.Catalog) (callee : Callee) (slot : Nat) : FunctionBindings.Formal :=
  match callee with
  | .localFunction _ => FunctionBindings.parameter catalog.locals slot
  | .packageFunction _ => ApplicationPackageCalls.inputFormal (catalog.library.parameterAt slot)

def packageLabel (text : Text) (info : Metadata) (name : NameSpan) (slot : Nat) : Bool :=
  sameName text (info.parameterAt slot).specName name

/-- Reverse scan of the selected formal slice. A duplicate spelling on
unspecialized metadata selects the highest matching slot. -/
def lastSlot (matchesName : Nat → Bool) (first : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => if matchesName (first + count) then first + count else lastSlot matchesName first count

theorem lastSlot_fold (matchesName : Nat → Bool) (first count : Nat) :
    lastSlot matchesName first count =
      (List.range' first count).foldl (fun previous i => if matchesName i then i else previous) 0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [lastSlot, List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

theorem lastSlot_iff {matchesName : Nat → Bool} {first count index : Nat} (positive : 0 < index) :
    lastSlot matchesName first count = index ↔
      first ≤ index ∧ index < first + count ∧ matchesName index = true ∧
        ∀ i, index < i → i < first + count → matchesName i = false := by
  induction count with
  | zero => simp [lastSlot]; omega
  | succ count ih =>
    by_cases matched : matchesName (first + count) = true
    · rw [lastSlot, ite_eq_left matched]
      constructor
      · rintro rfl
        exact ⟨by omega, by omega, matched, fun i above below => by omega⟩
      · rintro ⟨_, below, _, later⟩
        apply Classical.byContradiction
        intro different
        have absent := later (first + count) (by omega) (by omega)
        simp [matched] at absent
    · rw [lastSlot, ite_eq_right matched, ih]
      have absent := Bool.eq_false_iff.mpr matched
      constructor
      · rintro ⟨start, bound, name, later⟩
        refine ⟨start, by omega, name, ?_⟩
        intro i above below
        by_cases last : i = first + count
        · simpa only [last] using absent
        · exact later i above (by omega)
      · rintro ⟨start, bound, name, later⟩
        have different : index ≠ first + count := fun eq => matched (eq ▸ name)
        exact ⟨start, by omega, name, fun i above below => later i above (by omega)⟩

private theorem sameName_comm (text : Text) (a b : NameSpan) : sameName text a b = sameName text b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameName, Bool.and_eq_true]
  exact ⟨fun h => ⟨⟨h.1.2, h.1.1⟩, Predicate.equalName_symm h.2⟩,
    fun h => ⟨⟨h.1.2, h.1.1⟩, Predicate.equalName_symm h.2⟩⟩

theorem lastSlot_package (text : Text) (info : Metadata) (item : Routine) (name : NameSpan)
    (calls : ApplicationPackageCalls.Calls)
    (spelling : ∀ a b, calls.sameName text.bytes a b = sameName text a b) :
    lastSlot (packageLabel text info name) item.formalFirst item.count =
      ApplicationPackageCalls.namedSlot calls text.bytes info item name.first name.after := by
  rw [lastSlot_fold, ApplicationPackageCalls.namedSlot, ApplicationPackageCalls.formalSlots,
    List.range'_eq_map_range]
  congr 2
  funext previous i
  rw [packageLabel, spelling, sameName_comm]

def inputAssociation (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (position first last ordinal : Nat) (named : Bool) : Predicate.ActualAssociation :=
  match callee with
  | .localFunction _ => Predicate.functionAssociation text.bytes position catalog.locals first last ordinal named
  | .packageFunction _ =>
    let start := Compose.skipAt text.bytes position
    let after := Compose.nameAfter text.bytes start
    let payload := Compose.fixedAfter text.bytes after "=>" false
    if position = 0 then Predicate.invalidAssociation
    else if payload = 0 then
      if named then Predicate.invalidAssociation else ⟨ordinal, position, false⟩
    else
      let chosen := lastSlot (packageLabel text catalog.library ⟨start, after⟩) first (last + 1 - first)
      if chosen = 0 then Predicate.invalidAssociation else ⟨chosen, payload, true⟩

theorem inputAssociation_slot {text catalog callee position first last ordinal named}
    (within : first ≤ ordinal ∧ ordinal ≤ last)
    (chosen : (inputAssociation text catalog callee position first last ordinal named).formal ≠ 0) :
    first ≤ (inputAssociation text catalog callee position first last ordinal named).formal ∧
      (inputAssociation text catalog callee position first last ordinal named).formal ≤ last := by
  cases callee with
  | localFunction => exact Predicate.functionAssociation_formal within chosen
  | packageFunction =>
    let start := Compose.skipAt text.bytes position
    let stop := Compose.nameAfter text.bytes start
    let payload := Compose.fixedAfter text.bytes stop "=>" false
    let slot := lastSlot (packageLabel text catalog.library ⟨start, stop⟩) first (last + 1 - first)
    by_cases zero : position = 0
    · simp [inputAssociation, zero, Predicate.invalidAssociation] at chosen
    · by_cases missing : payload = 0
      · cases named <;> simp_all [inputAssociation, payload, stop, start, Predicate.invalidAssociation]
      · dsimp only [payload, stop, start] at missing
        by_cases absent : slot = 0
        · dsimp only [slot, stop, start] at absent
          simp [inputAssociation, zero, missing, absent, Predicate.invalidAssociation] at chosen
        · have selected := (lastSlot_iff (Nat.pos_of_ne_zero absent)).mp rfl
          change first ≤ slot ∧ slot < first + (last + 1 - first) ∧ _ at selected
          dsimp only [slot, stop, start] at absent
          simp only [inputAssociation, zero, missing, absent, ↓reduceIte]
          change first ≤ slot ∧ slot ≤ last
          omega

end Silver.ScalarFunctions.Occurrence
