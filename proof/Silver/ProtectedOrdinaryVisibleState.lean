module

public import Silver.ProtectedOrdinaryStateOrigins
public import Silver.ApplicationPackageVisibleReset

@[expose] public section

namespace Silver.ApplicationPackageFrameLayout.OrdinaryState
open Compose Predicate Packages ApplicationPackageEffects ApplicationPackageObjectRows

set_option backward.dsimp.instances true

/-- Metadata lookup selects the highest matching ordinal. Earlier matches do
not affect the selected state, including a protected component homonym. -/
theorem lookupFrom_selected {text : PackageBindings.Text} {name : PackageBindings.NameSpan}
    {itemName : Nat → PackageBindings.NameSpan} {count identity : Nat}
    (positive : 0 < identity) (active : identity ≤ count)
    (matching : PackageBindings.sameName text (itemName identity) name = true)
    (later : ∀ index, identity < index → index ≤ count →
      PackageBindings.sameName text (itemName index) name = false) :
    PackageBindings.lookupFrom text name itemName count = identity := by
  induction count with
  | zero => omega
  | succ count ih =>
    by_cases last : identity = count + 1
    · subst identity
      simp only [PackageBindings.lookupFrom, matching, ite_true]
    · rw [PackageBindings.lookupFrom, later (count + 1) (by omega) (Nat.le_refl _)]
      exact ih (by omega) (fun index after bounded => later index after (by omega))

section
attribute [local irreducible] PackageBindings.lookupFrom

/-- Freshness is needed only among ordinary declarations after the selected
state. The accepted source guards supply exactly this scope. -/
theorem ScopedDeclarations.lookupState {text : Source} {info : PackageBindings.Metadata}
    (source : ScopedDeclarations text info) {name : PackageBindings.NameSpan} {identity : Nat}
    (ordinary : info.protectedStateCount < identity) (active : identity ≤ info.states.length)
    (valid : PackageBindings.validName (ApplicationPackageNames.metadataText text) name = true)
    (same : Named.equalName text (info.stateAt identity).name.first (info.stateAt identity).name.after
      name.first name.after = true) :
    PackageBindings.lookupState (ApplicationPackageNames.metadataText text) info name = identity := by
  have positive : 0 < identity := by omega
  have matching : PackageBindings.sameName (ApplicationPackageNames.metadataText text)
      (info.stateAt identity).name name = true := by
    simp only [PackageBindings.sameName, source.origins.name positive active, valid, Bool.true_and]
    exact same
  have later (index : Nat) (after : identity < index) (bounded : index ≤ info.states.length) :
      PackageBindings.sameName (ApplicationPackageNames.metadataText text) (info.stateAt index).name name = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    simp only [PackageBindings.sameName, Bool.and_eq_true] at found
    have apart := source.ordinary identity index ordinary after bounded
    rw [equalName_trans same (equalName_symm found.2)] at apart
    contradiction
  exact lookupFrom_selected (text := ApplicationPackageNames.metadataText text) (name := name)
    (itemName := fun index => (info.stateAt index).name) (count := info.states.length)
    (identity := identity) positive active matching later

end

/-- A visible table containing no component defining spans can only map a
global row to the ordinary suffix of the actual metadata table. -/
theorem RowsOutside.ordinary {components ordinary : List PackageBindings.StateDeclaration}
    {rows : List Row} {info : PackageBindings.Metadata} {bound slot identity : Nat}
    {kind : FunctionBindings.ScalarKind} (outside : RowsOutside components rows)
    (states : info.states = components ++ ordinary)
    (scope : info.protectedStateCount = components.length)
    (selected : slotAddress bound info kind rows slot = .global identity) :
    info.protectedStateCount < identity := by
  have live := slotAddress_global selected
  have state := stateIndex_some live.2.2
  by_cases allowed : info.protectedStateCount < identity
  · exact allowed
  · apply False.elim
    have componentBound : identity - 1 < components.length := by omega
    have component : info.stateAt identity ∈ components := by
      simp only [PackageBindings.Metadata.stateAt, states, List.getD_eq_getElem?_getD,
        List.getElem?_append_left componentBound, List.getElem?_eq_getElem componentBound, Option.getD_some]
      exact List.getElem_mem componentBound
    have rowBound : slot - 1 < rows.length := by omega
    have member : rows.getD (slot - 1) {} ∈ rows := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem rowBound, Option.getD_some]
      exact List.getElem_mem rowBound
    exact outside _ member _ component state.2.2.2.2.1.symm

theorem stateIndex_of_matching {text : Source} {info : PackageBindings.Metadata}
    {kind : FunctionBindings.ScalarKind} {row : Row} {identity : Nat}
    (source : StateNames text info.states)
    (positive : 0 < identity) (active : identity ≤ info.states.length)
    (bare : row.qualifierFirst = 0) (sameKind : (info.stateAt identity).kind = kind)
    (first : (info.stateAt identity).name.first = row.first)
    (after : (info.stateAt identity).name.after = row.after) :
    stateIndex info kind row = some identity := by
  have matching : stateMatches info kind row (identity - 1) = true := by
    simp only [stateMatches, Nat.sub_add_cancel positive, bare, sameKind, first, after,
      and_self, decide_true]
  cases found : (List.range info.states.length).find? (stateMatches info kind row) with
  | none =>
    have absent := List.find?_eq_none.mp found (identity - 1) (List.mem_range.mpr (by omega))
    exact False.elim (absent matching)
  | some offset =>
    have bound := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have matchingFields := List.find?_some found
    simp only [stateMatches, decide_eq_true_eq] at matchingFields
    have equal := source.identity (by omega : 0 < offset + 1) (by omega) positive active
      (matchingFields.2.2.1.trans first.symm)
    simp only [stateIndex, found, Option.map_some, equal]

/-- A visible integer denotes the same positive state ordinal in the concrete
layout. Original declaration progression rules out duplicate defining spans. -/
theorem visible_integer_global {text : Source} {info : PackageBindings.Metadata}
    {context : ParseContext} (source : StateNames text info.states)
    {identity bound : Nat} (positive : 0 < identity)
    (visible : visibleState ApplicationPackageEffects.modelCalls text context info identity = true)
    (integer : (info.stateAt identity).kind = .integer) :
    (layout bound info context).integers
      (ScalarExpression.lookup text context.scalarNames
        (info.stateAt identity).name.first (info.stateAt identity).name.after) = .global identity := by
  have active := (visibleState_guard visible).1
  dsimp only [visibleState, ApplicationPackageEffects.modelCalls] at visible
  split at visible
  · contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at visible
    have bare := scalarLookupFrom_qualifier rfl visible.1.1
    simp only [QualifiedNames.qualifierMatches, ite_true, beq_iff_eq] at bare
    have live := ScalarExpression.lookup_bound text context.scalarNames
      (info.stateAt identity).name.first (info.stateAt identity).name.after
    have selected := stateIndex_of_matching source positive active
      (row := (scalarRows context).getD
        (ScalarExpression.lookup text context.scalarNames
          (info.stateAt identity).name.first (info.stateAt identity).name.after - 1) {})
      (by simpa only [scalarRows_get, ScalarExpression.lookup] using bare) integer
      (by simpa only [scalarRows_get] using visible.1.2.symm)
      (by simpa only [scalarRows_get] using visible.2.symm)
    simp only [layout, slotAddress, scalarRows, List.length_map,
      Nat.pos_of_ne_zero visible.1.1, live, and_self, ite_true, rowAddress] at *
    rw [selected]

theorem visible_boolean_global {text : Source} {info : PackageBindings.Metadata}
    {context : ParseContext} (source : StateNames text info.states)
    {identity bound : Nat} (positive : 0 < identity)
    (visible : visibleState ApplicationPackageEffects.modelCalls text context info identity = true)
    (boolean : (info.stateAt identity).kind = .boolean) :
    (layout bound info context).booleans
      (BooleanBindings.lookup text context.booleanNames
        (info.stateAt identity).name.first (info.stateAt identity).name.after) = .global identity := by
  have active := (visibleState_guard visible).1
  dsimp only [visibleState, ApplicationPackageEffects.modelCalls] at visible
  split at visible
  · contradiction
  · simp only [boolean, reduceCtorEq, ite_false] at visible
    split at visible
    · contradiction
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at visible
      have bare := booleanLookupFrom_qualifier rfl visible.1.1
      simp only [QualifiedNames.qualifierMatches, ite_true, beq_iff_eq] at bare
      have live := BooleanBindings.lookup_bound text context.booleanNames
        (info.stateAt identity).name.first (info.stateAt identity).name.after
      have selected := stateIndex_of_matching source positive active
        (row := (booleanRows context).getD
          (BooleanBindings.lookup text context.booleanNames
            (info.stateAt identity).name.first (info.stateAt identity).name.after - 1) {})
        (by simpa only [booleanRows_get, BooleanBindings.lookup] using bare) boolean
        (by simpa only [booleanRows_get] using visible.1.2.symm)
        (by simpa only [booleanRows_get] using visible.2.symm)
      simp only [layout, slotAddress, booleanRows, List.length_map,
        Nat.pos_of_ne_zero visible.1.1, live, and_self, ite_true, rowAddress] at *
      rw [selected]

/-- State_Target records exactly the global identity of an original bare
Integer actual. The spelling and lookup premises are supplied by the actual
target's source derivation; no visibility or effect endpoint is assumed. -/
theorem stateTarget_integer_iff {text : Source} {info : PackageBindings.Metadata}
    {context : ParseContext} (source : ScopedDeclarations text info)
    {components ordinary : List PackageBindings.StateDeclaration}
    (outside : RowsOutside components (scalarRows context))
    (states : info.states = components ++ ordinary)
    (scope : info.protectedStateCount = components.length)
    {position first after slot identity bound : Nat}
    (positive : 0 < identity) (slotPositive : slot ≠ 0)
    (skipped : skipAt text position = first) (ended : Compose.nameAfter text first = after)
    (valid : PackageBindings.validName (ApplicationPackageNames.metadataText text) ⟨first, after⟩ = true)
    (actual : ScalarExpression.lookup text context.scalarNames first after = slot) :
    stateTarget ApplicationPackageEffects.modelCalls text context info position = identity ↔
      (layout bound info context).integers slot = .global identity := by
  have actualDomain := (ApplicationPackageNames.Native.validName_domain valid).2
  constructor
  · intro target
    obtain ⟨selected, visible⟩ := stateTarget_selected target (Nat.ne_of_gt positive)
    change PackageBindings.lookupState _ info _ = identity at selected
    simp only [ApplicationPackageEffects.modelCalls, skipped, ended] at selected
    have nonzero : PackageBindings.lookupState (ApplicationPackageNames.metadataText text)
        info ⟨first, after⟩ ≠ 0 := selected ▸ Nat.ne_of_gt positive
    have spelling := PackageBindings.lookupFrom_found nonzero
    change PackageBindings.sameName _ (info.stateAt
      (PackageBindings.lookupState _ info ⟨first,after⟩)).name ⟨first,after⟩ = true at spelling
    rw [selected] at spelling
    simp only [PackageBindings.sameName, Bool.and_eq_true] at spelling
    have domain := (ApplicationPackageNames.Native.validName_domain spelling.1.1).2
    have original : ScalarExpression.lookup text context.scalarNames
        (info.stateAt identity).name.first (info.stateAt identity).name.after = slot :=
      (scalarLookup_retarget (Nat.ne_of_gt domain.1) domain.2.1
        (Nat.ne_of_gt actualDomain.1) actualDomain.2.1 spelling.2).trans actual
    have kind : (info.stateAt identity).kind = .integer := by
      cases choice : (info.stateAt identity).kind with
      | integer => rfl
      | boolean =>
        simp only [visibleState, ApplicationPackageEffects.modelCalls, choice, reduceCtorEq,
          original, ite_false] at visible
        split at visible <;> contradiction
    simpa only [original] using visible_integer_global source.origins positive visible kind (bound := bound)
  · intro selected
    have live := slotAddress_global selected
    have state := stateIndex_some live.2.2
    rw [scalarRows_get] at state
    dsimp only at state
    have named := source.origins.name state.1 state.2.1
    have domain := (ApplicationPackageNames.Native.validName_domain named).2
    have spelling := scalarLookupFrom_spelling actual slotPositive
    rw [← state.2.2.2.2.1, ← state.2.2.2.2.2] at spelling
    have found := source.lookupState (outside.ordinary states scope selected) state.2.1 valid spelling
    have original : ScalarExpression.lookup text context.scalarNames
        (info.stateAt identity).name.first (info.stateAt identity).name.after = slot :=
      (scalarLookup_retarget (Nat.ne_of_gt domain.1) domain.2.1
        (Nat.ne_of_gt actualDomain.1) actualDomain.2.1 spelling).trans actual
    have visible : visibleState ApplicationPackageEffects.modelCalls text context info identity = true := by
      simp [visibleState, ApplicationPackageEffects.modelCalls, Nat.not_lt.mpr state.2.1, named,
        state.2.2.2.1, original, slotPositive, state.2.2.2.2.1.symm, state.2.2.2.2.2.symm]
    apply stateTarget_of_visible (positive := Nat.ne_of_gt positive) (visible := visible)
    simpa only [ApplicationPackageEffects.modelCalls, skipped, ended] using found

theorem stateTarget_boolean_iff {text : Source} {info : PackageBindings.Metadata}
    {context : ParseContext} (source : ScopedDeclarations text info)
    {components ordinary : List PackageBindings.StateDeclaration}
    (outside : RowsOutside components (booleanRows context))
    (states : info.states = components ++ ordinary)
    (scope : info.protectedStateCount = components.length)
    {position first after slot identity bound : Nat}
    (positive : 0 < identity) (slotPositive : slot ≠ 0)
    (skipped : skipAt text position = first) (ended : Compose.nameAfter text first = after)
    (valid : PackageBindings.validName (ApplicationPackageNames.metadataText text) ⟨first, after⟩ = true)
    (noInteger : ScalarExpression.lookup text context.scalarNames first after = 0)
    (actual : BooleanBindings.lookup text context.booleanNames first after = slot) :
    stateTarget ApplicationPackageEffects.modelCalls text context info position = identity ↔
      (layout bound info context).booleans slot = .global identity := by
  have actualDomain := (ApplicationPackageNames.Native.validName_domain valid).2
  constructor
  · intro target
    obtain ⟨selected, visible⟩ := stateTarget_selected target (Nat.ne_of_gt positive)
    change PackageBindings.lookupState _ info _ = identity at selected
    simp only [ApplicationPackageEffects.modelCalls, skipped, ended] at selected
    have nonzero : PackageBindings.lookupState (ApplicationPackageNames.metadataText text)
        info ⟨first, after⟩ ≠ 0 := selected ▸ Nat.ne_of_gt positive
    have spelling := PackageBindings.lookupFrom_found nonzero
    change PackageBindings.sameName _ (info.stateAt
      (PackageBindings.lookupState _ info ⟨first,after⟩)).name ⟨first,after⟩ = true at spelling
    rw [selected] at spelling
    simp only [PackageBindings.sameName, Bool.and_eq_true] at spelling
    have domain := (ApplicationPackageNames.Native.validName_domain spelling.1.1).2
    have original : BooleanBindings.lookup text context.booleanNames
        (info.stateAt identity).name.first (info.stateAt identity).name.after = slot :=
      (booleanLookup_retarget (Nat.ne_of_gt domain.1) domain.2.1
        (Nat.ne_of_gt actualDomain.1) actualDomain.2.1 spelling.2).trans actual
    have scalarAbsent : ScalarExpression.lookup text context.scalarNames
        (info.stateAt identity).name.first (info.stateAt identity).name.after = 0 :=
      (scalarLookup_retarget (Nat.ne_of_gt domain.1) domain.2.1
        (Nat.ne_of_gt actualDomain.1) actualDomain.2.1 spelling.2).trans noInteger
    have kind : (info.stateAt identity).kind = .boolean := by
      cases choice : (info.stateAt identity).kind with
      | boolean => rfl
      | integer =>
        simp only [visibleState, ApplicationPackageEffects.modelCalls, choice, scalarAbsent,
          ne_eq, not_true_eq_false, decide_false, Bool.false_and, ite_true] at visible
        split at visible <;> contradiction
    simpa only [original] using visible_boolean_global source.origins positive visible kind (bound := bound)
  · intro selected
    have live := slotAddress_global selected
    have state := stateIndex_some live.2.2
    rw [booleanRows_get] at state
    dsimp only at state
    have named := source.origins.name state.1 state.2.1
    have domain := (ApplicationPackageNames.Native.validName_domain named).2
    have spelling := booleanLookupFrom_spelling actual slotPositive
    rw [← state.2.2.2.2.1, ← state.2.2.2.2.2] at spelling
    have found := source.lookupState (outside.ordinary states scope selected) state.2.1 valid spelling
    have original : BooleanBindings.lookup text context.booleanNames
        (info.stateAt identity).name.first (info.stateAt identity).name.after = slot :=
      (booleanLookup_retarget (Nat.ne_of_gt domain.1) domain.2.1
        (Nat.ne_of_gt actualDomain.1) actualDomain.2.1 spelling).trans actual
    have scalarAbsent : ScalarExpression.lookup text context.scalarNames
        (info.stateAt identity).name.first (info.stateAt identity).name.after = 0 :=
      (scalarLookup_retarget (Nat.ne_of_gt domain.1) domain.2.1
        (Nat.ne_of_gt actualDomain.1) actualDomain.2.1 spelling).trans noInteger
    have visible : visibleState ApplicationPackageEffects.modelCalls text context info identity = true := by
      simp [visibleState, ApplicationPackageEffects.modelCalls, Nat.not_lt.mpr state.2.1, named,
        state.2.2.2.1, scalarAbsent, original, slotPositive,
        state.2.2.2.2.1.symm, state.2.2.2.2.2.symm]
    apply stateTarget_of_visible (positive := Nat.ne_of_gt positive) (visible := visible)
    simpa only [ApplicationPackageEffects.modelCalls, skipped, ended] using found

theorem global_integer_original {text : Source} {info : PackageBindings.Metadata}
    {context : ParseContext} {bound slot identity : Nat}
    (declarations : StateNames text info.states)
    (selected : (layout bound info context).integers slot = .global identity) :
    OriginalRow context (.integer slot) := by
  have live := slotAddress_global selected
  have state := stateIndex_some live.2.2
  rw [scalarRows_get] at state
  dsimp only at state
  have domain := (ApplicationPackageNames.Native.validName_domain
    (declarations.name state.1 state.2.1)).2
  exact ⟨Nat.ne_of_gt live.1, by simpa only [scalarRows, List.length_map] using live.2.1,
    state.2.2.1, by rw [← state.2.2.2.2.1]; exact Nat.ne_of_gt domain.1,
    by rw [← state.2.2.2.2.1, ← state.2.2.2.2.2]; exact domain.2.1⟩

theorem global_integer_visible_of_lookup {text : Source} {context : ParseContext}
    {info : PackageBindings.Metadata} {bound slot identity : Nat}
    (source : StateNames text info.states)
    (selected : (layout bound info context).integers slot = .global identity)
    (found : OriginalLookup text context (.integer slot)) :
    visibleState ApplicationPackageEffects.modelCalls text context info identity = true := by
  have live := slotAddress_global selected
  have state := stateIndex_some live.2.2
  rw [scalarRows_get] at state
  dsimp only at state
  change ScalarExpression.lookup text context.scalarNames
    (ScalarExpression.binding context.scalarNames slot).first
    (ScalarExpression.binding context.scalarNames slot).after = slot at found
  rw [← state.2.2.2.2.1, ← state.2.2.2.2.2] at found
  simp [visibleState, ApplicationPackageEffects.modelCalls, Nat.not_lt.mpr state.2.1,
    source.name state.1 state.2.1, state.2.2.2.1, found, Nat.ne_of_gt live.1,
    state.2.2.2.2.1.symm, state.2.2.2.2.2.symm]

/-- The native reset selects precisely the written globals whose retained row
still resolves under the current lexical scope. No no-shadowing premise is
needed: hidden rows retain their global identity but are absent from the list. -/
theorem resetSlots_global_visible_iff {text : Source} {context : ParseContext}
    {info : PackageBindings.Metadata} {writes : PackageBindings.StateSet} {bound slot : Nat}
    (source : StateNames text info.states) :
    slot ∈ ApplicationPackageCalls.resetSlots ApplicationPackageCalls.modelCalls text context info writes
      ((List.range info.states.length).map (· + 1)) ↔
    (∃ identity, (layout bound info context).integers slot = .global identity ∧
      ScalarProcedures.Cell.integer identity ∈ info.effectCells writes) ∧
      OriginalLookup text context (.integer slot) := by
  unfold ApplicationPackageCalls.resetSlots
  constructor
  · intro member
    obtain ⟨index, present, found⟩ := List.mem_filterMap.mp member
    obtain ⟨offset, active, rfl⟩ := List.mem_map.mp present
    have bounded := List.mem_range.mp active
    dsimp only at found
    split at found
    · rename_i chosen
      cases found
      have global := visible_integer_global source (by omega : 0 < offset + 1) chosen.2.1 chosen.2.2 (bound := bound)
      have state := stateIndex_some (slotAddress_global global).2.2
      rw [scalarRows_get] at state
      dsimp only at state
      refine ⟨⟨offset + 1, global, ?_⟩, ?_⟩
      · have written := (PackageBindings.Metadata.effectCells_index
          (by omega : 0 < offset + 1) (by omega : offset + 1 ≤ info.states.length)).mpr chosen.1
        simpa only [PackageBindings.StateDeclaration.cell, chosen.2.2] using written
      · change ScalarExpression.lookup text context.scalarNames _ _ = _
        dsimp only [ApplicationPackageCalls.modelCalls]
        rw [← state.2.2.2.2.1, ← state.2.2.2.2.2]
    · contradiction
  · rintro ⟨⟨identity, global, written⟩, original⟩
    have live := slotAddress_global global
    have state := stateIndex_some live.2.2
    rw [scalarRows_get] at state
    dsimp only at state
    have selected : PackageBindings.StateSet.get writes identity = true :=
      (PackageBindings.Metadata.effectCells_index state.1 state.2.1).mp
        (by simpa only [PackageBindings.StateDeclaration.cell, state.2.2.2.1] using written)
    have visible := global_integer_visible_of_lookup source global original
    change ScalarExpression.lookup text context.scalarNames
      (ScalarExpression.binding context.scalarNames slot).first
      (ScalarExpression.binding context.scalarNames slot).after = slot at original
    rw [← state.2.2.2.2.1, ← state.2.2.2.2.2] at original
    apply List.mem_filterMap.mpr
    refine ⟨identity, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨identity - 1, List.mem_range.mpr (by omega), Nat.sub_add_cancel state.1⟩
    · simp only [ApplicationPackageCalls.modelCalls, selected, visible, state.2.2.2.1,
        and_self, ite_true, original]

/-- Hidden globals already at their declarations make the original visible
reset equal the full semantic global reset, without modifying either reader or
runtime state interpretation. The hidden-range invariant is derived separately
from original declaration and loop histories. -/
theorem resetSlotsFlow_source_hidden {text : Source} {context : ParseContext}
    {info : PackageBindings.Metadata} {writes : PackageBindings.StateSet} (bound : Nat)
    (source : StateNames text info.states)
    (capacity : context.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (ready : ScalarExpression.BodyReady context.scalarNames)
    (fields : ScalarStateFields info.states context.scalarNames) (flow : Flow)
    (hidden : ∀ slot identity, (layout bound info context).integers slot = .global identity →
      ¬OriginalLookup text context (.integer slot) → flow.scalars slot = context.analysis.declared slot) :
    ApplicationPackageCalls.resetSlotsFlow context.scalarNames
      (ApplicationPackageCalls.resetSlots ApplicationPackageCalls.modelCalls text context info writes
        ((List.range info.states.length).map (· + 1))) flow =
      resetGlobalFlow context.analysis.declared (layout bound info context) (info.effectCells writes) flow := by
  apply ApplicationPackageCalls.resetSlotsFlow_global_hidden
  · intro slot present
    exact ((resetSlots_global_visible_iff source (bound := bound)).mp present).1
  · intro slot present
    obtain ⟨⟨identity, selected, _⟩, _⟩ := (resetSlots_global_visible_iff source (bound := bound)).mp present
    have rows := fields.globalRows (bound := bound)
    have declared := (scalar_global_analysis capacity ready rows selected).1
    rw [← (rows slot identity selected).1] at declared
    exact declared
  · intro slot identity selected written omitted
    apply hidden slot identity selected
    intro visible
    exact omitted ((resetSlots_global_visible_iff source (bound := bound)).mpr ⟨⟨identity, selected, written⟩, visible⟩)

end Silver.ApplicationPackageFrameLayout.OrdinaryState
