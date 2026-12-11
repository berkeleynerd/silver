module

public import Silver.PackageBindingsEquations
public import Silver.PackageBindingsSourceChecks

@[expose] public section

namespace Silver.PackageBindings.SourceBridge
open Native

/-- New native helper meaning is established from exact typed bodies and the
three source-checked loop contracts. No declaration validity, effect locality or
package safety result is supplied as an interpretation premise. -/
theorem actual_source_correspondence : CheckedSource ∧
    ∀ calls, Primitives calls → Equations calls →
      (∀ name, calls.isIdentifier name = isIdentifier name) ∧
      (∀ text name, calls.validName text name = validName text name) ∧
      (∀ name unit, calls.inUnit name unit = inUnit name unit) ∧
      (∀ text left right, calls.sameName text left right = sameName text left right) ∧
      (∀ left right, calls.union left right = stateUnion left right) ∧
      (∀ effect count, calls.within effect count = within effect count) ∧
      (∀ text info, calls.validMetadata text info = validMetadata text info) ∧
      (∀ text info, calls.completeMetadata text info = completeMetadata text info) := by
  refine ⟨checked_source, ?_⟩
  intro calls primitives equations
  exact ⟨interpreted_identifier calls primitives equations, interpreted_validName calls primitives equations,
    interpreted_inUnit calls equations, interpreted_sameName calls primitives equations,
    interpreted_union calls equations, interpreted_within calls equations,
    interpreted_validMetadata calls primitives equations, interpreted_completeMetadata calls primitives equations⟩

/-- Both source helpers retain their own semantics. State ownership uses the
original private-spec prefix, and Main's spelling is checked within its unit. -/
theorem actual_protected_metadata_helpers : CheckedSource ∧
    ∀ calls, Primitives calls → Equations calls →
      (∀ info index, calls.stateUnit info index = stateUnit info index) ∧
      (∀ text info, calls.hasMainDeclaration text info = hasMainDeclaration text info) :=
  ⟨checked_source, fun calls primitives equations =>
    ⟨interpreted_stateUnit calls equations, interpreted_hasMainDeclaration calls primitives equations⟩⟩

/-- Routine-indexed callee rows use the original Routine_Index bound. The two
array-valued helpers can be interpreted on every input independently of the
source validity or reachability of a call. -/
theorem actual_callee_sets : CheckedSource ∧ ∀ calls, Equations calls →
    (∀ left right, calls.unionCallees left right = unionCallees left right) ∧
    (∀ set count, calls.withinCallees set count = withinCallees set count) := by
  refine ⟨checked_source, ?_⟩
  intro calls equations
  exact ⟨fun left right => (equations.unionCallees left right).trans (unionCallees_denotation calls left right),
    interpreted_withinCallees calls equations⟩

/-- The true-result projections exported by Valid_Metadata follow from its
source-interpreted body over the same unrestricted text and metadata domain. -/
theorem validMetadata_name_and_main (calls : Calls) (primitives : Primitives calls)
    (equations : Equations calls) (text : Text) (info : Metadata)
    (accepted : calls.validMetadata text info = true) :
    calls.validName text ⟨info.nameFirst, info.nameAfter⟩ = true ∧
      (info.units .mainBody).first ≤ text.bytes.length + 1 := by
  rw [interpreted_validMetadata calls primitives equations] at accepted
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at accepted
  have initial := of_decide_eq_true accepted.1
  constructor
  · rw [interpreted_validName calls primitives equations]
    exact accepted.2.1
  · have layout := initial.2.2.2
    rcases layout with ⟨_, _, _, _, _, beforeEnd, last⟩
    omega

theorem executable_lookups (calls : Calls) (primitives : Primitives calls) (equations : Equations calls)
    (text : Text) (info : Metadata) (name : NameSpan) :
    calls.lookupExport text info name = lookupExport text info name ∧
    calls.lookupState text info name = lookupState text info name ∧
    (∀ completedOnly, info.completed ≤ info.routines.length →
      calls.lookupRoutine text info name completedOnly = lookupRoutine text info name completedOnly) := by
  constructor
  · rw [equations.lookupExport, interpreted_exportLookup calls primitives equations text info name _ (by omega)]
    rfl
  constructor
  · rw [equations.lookupState, interpreted_stateLookup calls primitives equations text info name _ (by omega)]
    rfl
  · intro completedOnly bound
    rw [equations.lookupRoutine text info name completedOnly bound,
      interpreted_routineLookup calls primitives equations text info name _ (by split <;> omega)]
    rfl

theorem model_interpreted : Primitives modelCalls ∧ Equations modelCalls :=
  ⟨model_primitives, model_equations⟩

end Silver.PackageBindings.SourceBridge
