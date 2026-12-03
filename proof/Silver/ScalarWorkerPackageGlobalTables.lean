module

public import Silver.ScalarWorkerPackageGlobalNames
public import Silver.ApplicationPackageGlobalShadowHistory

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageObjectRows ApplicationPackageFrameLayout ApplicationPackageInitializers

/-- Each global flag has a permitted bare spelling distinct from every Integer
in the same frame. New_Name_Allowed queries both native lookup tables. -/
structure GlobalNames (text : Source) (scalars : ScalarExpression.Environment)
    (flags : BooleanBindings.Environment) : Prop where
  scalar : ScalarNames text scalars
  boolean : ∀ row ∈ flags, row.qualifierFirst = 0 ∧ Named.forbiddenName text row.first row.after = false
  apart : ∀ row ∈ scalars, ∀ flag ∈ flags, Named.equalName text row.first row.after flag.first flag.after = false

theorem GlobalNames.empty (text : Source) : GlobalNames text [] [] := ⟨by simp [ScalarNames], by simp, by simp⟩

private theorem flagLookupFrom_zero_apart {text : Source} {names : BooleanBindings.Environment}
    {first after count index : Nat}
    (missing : BooleanBindings.lookupFrom text names first after count = 0)
    (positive : first ≠ 0) (ordered : first < after) (indexPositive : 0 < index) (active : index ≤ count)
    (bare : (BooleanBindings.binding names index).qualifierFirst = 0) :
    Named.equalName text (BooleanBindings.binding names index).first
      (BooleanBindings.binding names index).after first after = false := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [BooleanBindings.lookupFrom, positive, Nat.not_le.mpr ordered, or_self, ite_false] at missing
    split at missing
    · omega
    · rename_i absent
      by_cases last : index = count + 1
      · subst index
        simpa only [QualifiedNames.qualifierMatches, ite_true, bare, beq_self_eq_true, Bool.and_true] using
          Bool.eq_false_iff.mpr absent
      · exact ih missing (by omega)

private theorem flagLookup_zero_row {text : Source} {names : BooleanBindings.Environment}
    {first after : Nat} {row : BooleanBindings.Binding}
    (missing : BooleanBindings.lookup text names first after = 0)
    (positive : first ≠ 0) (ordered : first < after) (member : row ∈ names)
    (bare : row.qualifierFirst = 0) : Named.equalName text row.first row.after first after = false := by
  obtain ⟨offset, within, atOffset⟩ := List.getElem_of_mem member
  have installedBinding : BooleanBindings.binding names (offset + 1) = row := by
    simp only [BooleanBindings.binding, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem within, Option.getD_some, atOffset]
  have apart := flagLookupFrom_zero_apart missing positive ordered
    (by omega : 0 < offset + 1) (by omega) (installedBinding ▸ bare)
  simpa only [installedBinding] using apart


theorem GlobalNames.object {reader : BooleanElaboration.Native.Reader} {text : Source} {frame : ParserState}
    {info : Metadata} {out : ObjectResult} (prior : GlobalNames text frame.scalarNames frame.booleanNames)
    (parsed : objectStep (modelObjectCalls reader) text frame info false = out) (present : out.frame.position ≠ 0) :
    GlobalNames text out.frame.scalarNames out.frame.booleanNames := by
  obtain ⟨storage, integers, booleans⟩ := objectStep_storage parsed present
  have guards := (objectStep_name_guards (parsed ▸ present)).2
  have name := parsed ▸ (objectStep_rows reader text frame info false (parsed ▸ present)).2.nameEq
  rw [← name] at guards
  have span := newNameAllowed_span _ _ _ _ _ guards
  simp only [newNameAllowed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at guards
  have allowed : Named.forbiddenName text out.name.first out.name.after = false := guards.1.1.1.1.1.2
  have missingInteger : ScalarExpression.lookup text frame.scalarNames out.name.first out.name.after = 0 :=
    guards.1.1.2.2.1
  have missingFlag : BooleanBindings.lookup text frame.booleanNames out.name.first out.name.after = 0 :=
    guards.1.1.2.2.2.2.2.1
  refine ⟨object_scalar_names prior.scalar parsed present, ?_, ?_⟩
  · intro flag member
    cases k : out.mark.kind with
    | integer =>
      obtain ⟨_, _, kept⟩ := storage.integerStorage k
      exact prior.boolean flag (booleans.subset (kept ▸ member))
    | boolean =>
      obtain ⟨_, stored, _⟩ := storage.booleanStorage k
      rw [stored] at member
      rcases List.mem_append.mp member with old | installed
      · exact prior.boolean flag (booleans.subset old)
      · cases List.mem_singleton.mp installed
        exact ⟨rfl, allowed⟩
  · intro row scalarMember flag flagMember
    cases k : out.mark.kind with
    | integer =>
      obtain ⟨_, installed, kept⟩ := storage.integerStorage k
      have earlier := booleans.subset (kept ▸ flagMember)
      rw [installed] at scalarMember
      rcases List.mem_append.mp scalarMember with old | added
      · exact prior.apart row (integers.subset old) flag earlier
      · cases List.mem_singleton.mp added
        exact equalName_false_symm (flagLookup_zero_row missingFlag (Nat.ne_of_gt span.1) span.2
          earlier (prior.boolean _ earlier).1)
    | boolean =>
      obtain ⟨_, installed, kept⟩ := storage.booleanStorage k
      have earlier := integers.subset (kept ▸ scalarMember)
      rw [installed] at flagMember
      rcases List.mem_append.mp flagMember with old | added
      · exact prior.apart row earlier flag (booleans.subset old)
      · cases List.mem_singleton.mp added
        exact scalarLookup_zero_row missingInteger (Nat.ne_of_gt span.1) span.2 earlier (prior.scalar _ earlier).1

private theorem spelling_word {text word : Source} {a b c d : Nat}
    (same : Named.equalName text a b c d = true) (spells : Named.nameIs text c d word = true) :
    Named.nameIs text a b word = true := by
  simp only [Named.equalName, Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at same spells ⊢
  refine ⟨same.1.trans spells.1, fun i => ?_⟩
  exact (same.2 ⟨i.val, by have := same.1; have := spells.1; omega⟩).trans (spells.2 i)

/-- On a Boolean table hit, neither a scalar hit nor the bare abs operator
can preempt the static Boolean binding. Its spelling misses the declaring mask. -/
theorem GlobalNames.boolean_hit {text : Source} {s : ParserState} {first after p : Nat} {ref : QualifiedNames.Reference}
    (rows : GlobalNames text s.scalarNames s.booleanNames) (fresh : newNameAllowed text s first after false = true)
    (source : QualifiedNames.At text p ref)
    (found : BooleanBindings.lookup text s.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter ≠ 0) :
    ScalarExpression.lookup text s.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter = 0 ∧
      (ref.qualifierFirst = 0 → Named.nameIs text ref.first ref.after [97, 98, 115] = false ∧
        ¬ ((initializationContext s first after).maskFirst ≠ 0 ∧
          Named.equalName text (initializationContext s first after).maskFirst (initializationContext s first after).maskAfter
            ref.first ref.after = true)) := by
  let flag := BooleanBindings.lookup text s.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  have fbound : flag ≤ s.booleanNames.length := BooleanBindings.lookup_bound text s.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  have fmem : BooleanBindings.binding s.booleanNames flag ∈ s.booleanNames := by
    have pos : flag ≠ 0 := found
    simp only [BooleanBindings.binding, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega :
      flag - 1 < s.booleanNames.length), Option.getD_some]
    exact List.getElem_mem ..
  have matched := booleanLookupFrom_qualifier (text := text) (names := s.booleanNames) (count := s.booleanNames.length)
    (index := flag) (first := ref.first) (after := ref.after) (qualifierFirst := ref.qualifierFirst)
    (qualifierAfter := ref.qualifierAfter) rfl found
  have plain : ref.qualifierFirst = 0 := by
    apply Classical.byContradiction
    intro dotted
    simp [QualifiedNames.qualifierMatches, dotted, (rows.boolean _ fmem).1] at matched
  have tail : ref.qualifierAfter = 0 := by
    cases source with
    | bare => rfl
    | qualified positive _ _ _ _ => exact False.elim ((Nat.ne_of_gt positive) plain)
  have selected : BooleanBindings.lookup text s.booleanNames ref.first ref.after = flag := by
    simp only [flag, plain, tail]
  have spelled := booleanLookupFrom_spelling selected (show flag ≠ 0 from found)
  constructor
  · apply Classical.byContradiction
    intro used
    let slot := ScalarExpression.lookup text s.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter
    have bound : slot ≤ s.scalarNames.length := ScalarExpression.lookup_bound text s.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter
    have member : ScalarExpression.binding s.scalarNames slot ∈ s.scalarNames := by
      have pos : slot ≠ 0 := used
      simp only [ScalarExpression.binding, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega :
        slot - 1 < s.scalarNames.length), Option.getD_some]
      exact List.getElem_mem ..
    have selectedInteger : ScalarExpression.lookup text s.scalarNames ref.first ref.after = slot := by
      simp only [slot, plain, tail]
    have integer := scalarLookupFrom_spelling selectedInteger (show slot ≠ 0 from used)
    have same := equalName_trans integer (equalName_symm spelled)
    rw [rows.apart _ member _ fmem] at same
    contradiction
  · intro bare
    constructor
    · apply Bool.eq_false_iff.mpr
      intro abs
      have reserved : Named.forbiddenName text (BooleanBindings.binding s.booleanNames flag).first
          (BooleanBindings.binding s.booleanNames flag).after = true :=
        List.any_eq_true.mpr ⟨[97,98,115], (by decide : [97,98,115] ∈ Named.forbiddenNames), spelling_word spelled abs⟩
      rw [(rows.boolean _ fmem).2] at reserved
      contradiction
    · have span := newNameAllowed_span _ _ _ _ _ fresh
      simp only [initializationContext, span.1, span.2, and_self, ↓reduceIte]
      intro masked
      cases source with
      | @bare bytes last positive identifier undotted =>
        have missing : BooleanBindings.lookup text s.booleanNames first after = 0 := by
          simp only [newNameAllowed, Bool.and_eq_true, decide_eq_true_eq] at fresh
          exact fresh.1.1.2.2.2.2.2.1
        have domain := Named.identifier_bounds identifier
        have equal := ApplicationPackageEffects.booleanLookup_retarget (names := s.booleanNames)
          (Nat.ne_of_gt span.1) span.2 (Nat.ne_of_gt positive) domain.2.2.1 masked.2
        exact found (equal.symm.trans missing)
      | qualified positive _ _ _ _ => exact (Nat.ne_of_gt positive) bare

end Silver.ScalarFunctions.Initializers.PackageNoCalls
