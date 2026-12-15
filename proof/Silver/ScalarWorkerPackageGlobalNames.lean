module

public import Silver.ApplicationPackageVisibleStateLayout
public import Silver.ApplicationPackageExpressionEffects
public import Silver.ScalarCallMixedGroupMarks
public import Silver.ScalarInitializerPackageNoCallsFlags

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open Compose Compose.Expressions Predicate PackageBindings ScalarFunctions.Occurrence.Mixed
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageObjectRows ApplicationPackageInitializers

/-- Every Integer slot was introduced by the package's own declaration
after New_Name_Allowed checked its identifier. -/
def ScalarNames (text : Source) (names : ScalarExpression.Environment) : Prop :=
  ∀ row ∈ names, row.qualifierFirst = 0 ∧ Named.forbiddenName text row.first row.after = false

theorem object_scalar_names {reader : BooleanElaboration.Native.Reader} {text : Source} {frame : ParserState}
    {info : Metadata} {out : ObjectResult} (prior : ScalarNames text frame.scalarNames)
    (parsed : objectStep (modelObjectCalls reader) text frame info false = out) (present : out.frame.position ≠ 0) :
    ScalarNames text out.frame.scalarNames := by
  obtain ⟨storage, kept, _⟩ := objectStep_storage parsed present
  intro row member
  cases kind : out.mark.kind with
  | integer =>
    obtain ⟨_, stored, _⟩ := storage.integerStorage kind
    rw [stored] at member
    rcases List.mem_append.mp member with old | added
    · exact prior row (kept.subset old)
    · cases List.mem_singleton.mp added
      have guards := (ApplicationPackageFrameLayout.objectStep_name_guards (parsed ▸ present)).2
      have name := parsed ▸ (objectStep_rows reader text frame info false (parsed ▸ present)).2.nameEq
      rw [← name] at guards
      simp only [newNameAllowed, Bool.and_eq_true, Bool.not_eq_true'] at guards
      exact ⟨rfl, guards.1.1.1.1.1.2⟩
  | boolean =>
    obtain ⟨_, _, preserved⟩ := storage.booleanStorage kind
    exact prior row (kept.subset (preserved ▸ member))

private theorem subtype_scalars {text : Source} {before after : ParserState}
    (read : SubtypeDeclarationAt text false before after) : after.scalarNames = before.scalarNames := by
  cases read
  rfl

theorem specification_step_scalars {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before after : SpecificationState} {inventory : SpecificationSyntax}
    (source : inventory.SourceAt reader text before after) (prior : ScalarNames text before.exports.scalarNames) :
    ScalarNames text after.exports.scalarNames := by
  cases inventory with
  | routine =>
    change specificationRoutine (modelSpecificationCalls reader) text before = .next after at source
    dsimp only [specificationRoutine] at source
    split at source
    · contradiction
    · obtain ⟨rfl, _⟩ := continue_specification_next source
      exact prior
  | subtype item =>
    have run := source.1
    dsimp only [specificationSubtype, modelSpecificationCalls] at run
    split at run
    · contradiction
    · rename_i present
      have scalars := subtype_scalars (subtype_declaration_sound text before.exports false present)
      split at run
      · contradiction
      · unfold appendExport at run
        obtain ⟨rfl, _⟩ := continue_specification_next run
        exact scalars.symm ▸ prior
  | object out item =>
    have run := source.1
    have parsed := source.2.1
    have accepted := specification_object_present parsed run
    dsimp only [specificationObject, modelSpecificationCalls] at run
    simp only [parsed, accepted.1, accepted.2, decide_false, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ite_false] at run
    unfold appendExport at run
    obtain ⟨rfl, _⟩ := continue_specification_next run
    exact object_scalar_names prior parsed accepted.1

theorem specification_start_scalars (calls : SpecificationCalls) (text : Source) (info : Metadata)
    {state : SpecificationState} (entered : specificationStart calls text info = .loop state) :
    ScalarNames text state.exports.scalarNames := by
  dsimp only [specificationStart] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      exact fun _ h => (List.not_mem_nil h).elim

/-- Global package tables contain no qualified Integer names, including on a
prefix that subsequently rejects. Both rows and the final export frame inherit
this fact from the declaration that introduced the name. -/
theorem specification_scalars {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before : SpecificationState} {rows : List SpecificationItem} {exit : SpecificationExit}
    (history : SpecificationInventories reader text before rows exit) (prior : ScalarNames text before.exports.scalarNames) :
    (∀ row ∈ rows, ScalarNames text row.before.exports.scalarNames) ∧
      (match exit with | .returned _ => True | .ready state => ScalarNames text state.exports.scalarNames) := by
  induction history with
  | returned => exact ⟨by simp, trivial⟩
  | ready step =>
    cases specification_ready_same step
    exact ⟨by simp, prior⟩
  | @next row rows exit _ source _ ih =>
    obtain ⟨later, final⟩ := ih (specification_step_scalars source prior)
    refine ⟨fun item member => (List.mem_cons.mp member).elim (fun eq => eq ▸ prior) (later item), ?_⟩
    cases exit <;> exact final

theorem globals_scalars {reader : BooleanElaboration.Native.Reader} {calls : UnitCalls} {text : Source}
    {before after : UnitState} {rows : List StateObject} (history : StateObjects calls text before rows after)
    (original : ∀ row ∈ rows, calls.objectAt text row.before.globals row.before.info false =
      objectStep (modelObjectCalls reader) text row.before.globals row.before.info false)
    (prior : ScalarNames text before.globals.scalarNames) :
    (∀ row ∈ rows, ScalarNames text row.before.globals.scalarNames) ∧ ScalarNames text after.globals.scalarNames := by
  induction history with
  | finished => exact ⟨by simp, prior⟩
  | @added row following after _ _ _ parsed advanced _ _ ih =>
    have following := object_scalar_names prior ((original row List.mem_cons_self).symm.trans parsed) (by omega)
    obtain ⟨later, final⟩ := ih (fun r mem => original r (List.mem_cons_of_mem _ mem)) following
    exact ⟨fun r mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ prior) (later r), final⟩

private theorem qualified_scalar_absent {text : Source} {names : ScalarExpression.Environment}
    (bare : ScalarNames text names) (ref : QualifiedNames.Reference) (qualified : ref.qualifierFirst ≠ 0) :
    ScalarExpression.lookup text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter = 0 := by
  let slot := ScalarExpression.lookup text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  change slot = 0
  apply Classical.byContradiction
  intro positive
  have fits : slot ≤ names.length := ScalarExpression.lookup_bound text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  have inside : slot - 1 < names.length := by omega
  have member : ScalarExpression.binding names slot ∈ names := by
    simp only [ScalarExpression.binding, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]
    exact List.getElem_mem ..
  have matched := scalarLookupFrom_qualifier (text := text) (names := names) (first := ref.first)
    (after := ref.after) (count := names.length) (qualifierFirst := ref.qualifierFirst)
    (qualifierAfter := ref.qualifierAfter) (index := slot) rfl positive
  simp [QualifiedNames.qualifierMatches, qualified, (bare _ member).1] at matched

/-- A declaration masks a bounded name absent from both value tables. Ordinary
objects check this directly. Protected components first remove shadowed outer
bindings and use the resulting frame. -/
structure DeclarationMask (text : Source) (state : ParserState) (first after : Nat) : Prop where
  span : ValidName text first after
  scalar : ScalarExpression.lookup text state.scalarNames first after = 0
  boolean : BooleanBindings.lookup text state.booleanNames first after = 0

theorem DeclarationMask.of_allowed {text : Source} {state : ParserState} {first after : Nat}
    (fresh : newNameAllowed text state first after false = true) (bound : after ≤ text.length + 1) :
    DeclarationMask text state first after := by
  have span := newNameAllowed_span _ _ _ _ _ fresh
  simp only [newNameAllowed, Bool.and_eq_true, decide_eq_true_eq] at fresh
  exact ⟨⟨span.1, span.2, bound⟩, fresh.1.1.2.2.1, fresh.1.1.2.2.2.2.2.1⟩

/-- A qualified reference misses every bare scalar. A bare reference with
the masked spelling misses by the lookup in the initializer's own frame. -/
theorem hidden_scalar_absent {text : Source} {state : ParserState} {first after p : Nat}
    (bare : ScalarNames text state.scalarNames) (mask : DeclarationMask text state first after)
    (bounded : p ≤ text.length + 1)
    (masked : sameName ⟨1, text⟩ (head (QualifiedNames.read text p)) ⟨first, after⟩ = true) :
    let ref := QualifiedNames.read text p
    ScalarExpression.lookup text state.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter = 0 := by
  let ref := QualifiedNames.read text p
  change ScalarExpression.lookup text state.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter = 0
  by_cases plain : ref.qualifierFirst = 0
  · have spans := (QualifiedNames.read_bounds text p bounded).2.1
    have tail : ref.qualifierAfter = 0 := spans.elim And.right (fun h => False.elim ((Nat.ne_of_gt h.1) plain))
    change sameName ⟨1, text⟩ (head ref) ⟨first, after⟩ = true at masked
    simp only [head, plain, ↓reduceIte, sameName, Bool.and_eq_true] at masked
    have a := (ApplicationPackageNames.Native.validName_domain masked.1.1).2
    have b := (ApplicationPackageNames.Native.validName_domain masked.1.2).2
    rw [plain, tail]
    exact (ApplicationPackageEffects.scalarLookup_retarget (Nat.ne_of_gt a.1) a.2.1 (Nat.ne_of_gt b.1)
      b.2.1 masked.2).trans mask.scalar
  · exact qualified_scalar_absent bare ref plain

end Silver.ScalarFunctions.Initializers.PackageNoCalls
