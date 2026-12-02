module

public import Silver.ScalarInitializerMainDeclarationPath
public import Silver.PredicateStringActualBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence StringObjectBounds

/-- An installed dynamic String originated in the process argument. A null
object keeps its actual two endpoints. A nonnull object's endpoints agree
with those of the canonical input. -/
def TextNames.DynamicBounds (names : TextNames) (input : Source) (store : TextStore) : Prop :=
  ∀ i cell, names i = some cell → cell.domain = .argument →
    (store i).bounds.NullEquivalent (.canonical input.length)

private theorem noLength {e : TextEstimate} {input : Source} {v : TextValue}
    (fit : e.Fits input v) (fixed : e.length.staticLength = 0) (dynamic : e.length.dynamicCount = 0) :
    v.bounds.length = 0 := by
  have upper := fit.2.1.2.2
  simpa only [LengthSummary.upper, Bindings.Summary.length, fixed, dynamic, Nat.zero_mul,
    Nat.add_zero, Nat.le_zero, fit.1.length] using upper

private theorem concatLength {a b e : TextEstimate} (read : a.concatenate b = some e) :
    e.length = a.length.add b.length := by
  unfold TextEstimate.concatenate at read
  dsimp only at read
  split at read
  · contradiction
  · split at read
    · cases read
      rfl
    · split at read
      · contradiction
      · split at read <;> cases read <;> rfl

private theorem concatGeometry {left right out : TextValue} (read : left.concatenate right = some out) :
    out.bounds = left.bounds.concatenate right.bounds := by
  unfold TextValue.concatenate at read
  split at read <;> cases read <;> rfl

private theorem appendEmpty {left right : Bounds} {n : Nat}
    (origin : left.NullEquivalent (.canonical n)) (empty : right.length = 0) (valid : right.Valid) :
    (left.concatenate right).NullEquivalent (.canonical n) := by
  cases null : left.isNull with
  | false =>
    simpa only [Bounds.concatenate_of_nonnull _ _ null, empty, Int.ofNat_zero, Int.add_zero] using origin
  | true =>
    have inputZero : n = 0 := (Bounds.canonical_length n).symm.trans
      (origin.length_eq.symm.trans ((Bounds.null_iff_length_zero _).mp null))
    rw [Bounds.concatenate_null_left _ _ null, inputZero]
    exact Bounds.NullEquivalent.canonical_zero valid ((Bounds.null_iff_length_zero _).mpr empty)

/-- A checked term with exactly one dynamic contribution and no static
bytes copies the reached argument bounds. Concatenating a shifted null
slice in either position preserves the required null equivalence. -/
private theorem dynamicTerm {names : TextNames} {store : TextStore} {caller : Caller} {checker : Checker}
    {evaluator : Evaluator} {flow : Predicate.Flow} {state : ScalarFunctions.State}
    (calls : Agrees caller.Allows checker evaluator) (allowed : caller.Allows flow state)
    (strings : names.Fits state.input store) (printable : Bindings.Printable state.input)
    (cap : state.input.length ≤ maxSourceLength) (origin : names.DynamicBounds state.input store)
    (term : TextTerm) {e : TextEstimate} {v : TextValue}
    (checked : term.check names caller checker flow = some e)
    (ran : term.evaluate store evaluator state = some v)
    (fixed : e.length.staticLength = 0) (dynamic : e.length.dynamicCount = 1) :
    v.bounds.NullEquivalent (.canonical state.input.length) := by
  have fit (t : TextTerm) {estimate value} (check : t.check names caller checker flow = some estimate)
      (result : t.evaluate store evaluator state = some value) : estimate.Fits state.input value := by
    obtain ⟨_, read, sound⟩ := t.sound calls allowed strings printable cap check
    cases Option.some.inj (read.symm.trans result)
    exact sound
  induction term generalizing e v with
  | literal bytes =>
    unfold TextTerm.check at checked
    split at checked <;> cases checked
    contradiction
  | reference i =>
    obtain ⟨cell, found, rfl⟩ := Option.map_eq_some_iff.mp checked
    cases ran
    cases domain : cell.domain with
    | fixed b => simp [domain, TextDomain.estimate, TextEstimate.fixed, LengthSummary.ofExact, Bindings.Bound.summary] at dynamic
    | argument => exact origin i cell found domain
  | argument =>
    have safe := (fit .argument checked ran).1.bounds
    cases ran
    exact Bounds.NullEquivalent.refl safe
  | image term =>
    obtain ⟨cell, _, h⟩ := Option.bind_eq_some_iff.mp checked
    cases h
    unfold LengthSummary.ofImage at dynamic
    split at dynamic <;> contradiction
  | slice i lo hi =>
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    split at tail <;> cases tail
    contradiction
  | characterAt i index =>
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    split at tail <;> cases tail
    contradiction
  | concatenate left right ihLeft ihRight =>
    obtain ⟨a, checkedLeft, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, checkedRight, combined⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨l, ranLeft, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨r, ranRight, joined⟩ := Option.bind_eq_some_iff.mp rest
    have len := concatLength combined
    rw [len] at fixed dynamic
    change a.length.staticLength + b.length.staticLength = 0 at fixed
    change a.length.dynamicCount + b.length.dynamicCount = 1 at dynamic
    have leftFixed : a.length.staticLength = 0 := by omega
    have rightFixed : b.length.staticLength = 0 := by omega
    rw [concatGeometry joined]
    by_cases leftEmpty : a.length.dynamicCount = 0
    · have empty := noLength (fit left checkedLeft ranLeft) leftFixed leftEmpty
      rw [Bounds.concatenate_null_left _ _ ((Bounds.null_iff_length_zero _).mpr empty)]
      exact ihRight checkedRight ranRight rightFixed (by omega)
    · have fitted := fit right checkedRight ranRight
      exact appendEmpty (ihLeft checkedLeft ranLeft leftFixed (by omega))
        (noLength fitted rightFixed (by omega)) fitted.1.bounds

private theorem dynamicCoefficients {e : TextEstimate} (accepted : e.accepts .argument = true) :
    e.length.staticLength = 0 ∧ e.length.dynamicCount = 1 := by
  have exactLength := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1
  change e.length.exact = some Bindings.Bound.argument.summary at exactLength
  unfold LengthSummary.exact at exactLength
  split at exactLength
  · have same := Option.some.inj exactLength
    exact ⟨congrArg Bindings.Summary.staticLength same, congrArg Bindings.Summary.dynamicCount same⟩
  · contradiction

private theorem installDynamic {args : Inputs} {ctx : EntryContext} {facts : Facts} {stores : Stores}
    (s : Scope) (entry : args.Fits ctx) (fit : facts.Fits args stores) (prior : facts.texts.DynamicBounds args.input stores.texts)
    (ready : s.Ready ctx (s.caller ctx facts)) (target : Target) (rhs : target.Operand) (a : target.Abstract) (v : target.Concrete)
    (checked : target.check facts (s.caller ctx facts) (s.checker ctx (s.caller ctx facts)) (s.flow ctx facts) rhs = some a)
    (ran : target.evaluate stores (s.evaluator args.globals) (s.state args stores) rhs = some v) :
    (target.installFacts facts (s.caller ctx facts) rhs a).texts.DynamicBounds args.input (target.installStores stores v).texts := by
  cases target with
  | integer | boolean | integerArray | booleanArray | metadata => exact prior
  | text index cell =>
    change TextValue at v
    change TextTerm at rhs
    intro i new found dynamic
    change Bindings.put facts.texts index (some cell) i = some new at found
    change (Bindings.put stores.texts index v i).bounds.NullEquivalent (.canonical args.input.length)
    by_cases same : i = index
    · subst i
      rw [Bindings.put_same] at found ⊢
      cases Option.some.inj found
      obtain ⟨e, check, selected⟩ := Option.bind_eq_some_iff.mp checked
      split at selected
      · rename_i accepted
        rw [dynamic] at accepted
        have factors := dynamicCoefficients accepted
        exact dynamicTerm (Scope.agrees ready entry) (s.allowed entry fit) fit.texts entry.printable entry.capacity
          prior rhs check ran factors.1 factors.2
      · contradiction
    · rw [Bindings.put_other _ _ _ _ same] at found ⊢
      exact prior i new found dynamic

/-- Every dynamic cell retains the argument's actual origin through the
source-order declaration writes. Each step uses its own admitted expression
and its exact successful operand evaluation. -/
theorem Trace.dynamicBounds {ctx : EntryContext} {args : Inputs} {initial before rows final after}
    (trace : Trace ctx args initial before rows final after) (entry : args.Fits ctx)
    (formed : Formed ctx initial rows) (fit : initial.Fits args before)
    (origins : initial.texts.DynamicBounds args.input before.texts) : final.texts.DynamicBounds args.input after.texts := by
  induction trace with
  | done => exact origins
  | @step facts stores d rest final after a v admitted read _ nextFit _ ih =>
    have origin := installDynamic d.scope entry fit origins formed.1.ready d.target d.rhs a v admitted read
    exact ih (formed.2.2 a admitted) nextFit origin

def TextStore.bounds (store : TextStore) : BoundsStore := fun i => (store i).bounds

private theorem compatible {names : Bindings.BindingEnvironment} {input : Source} {store : TextStore}
    (fit : (TextNames.ofBindings names).Fits input store) (origins : (TextNames.ofBindings names).DynamicBounds input store) :
    (TextStore.bounds store).Compatible names input := by
  intro i info member
  let cell := TextCell.ofBinding info
  have selected : TextNames.ofBindings names i = some cell := by
    simp only [TextNames.ofBindings, member, Option.map_some]
    rfl
  cases dynamic : info.dynamic with
  | false =>
    have matching := fit i cell selected
    have domain : cell.domain = .fixed (Compose.BindingInfo.objectBounds info) := by simp only [cell, TextCell.ofBinding, dynamic, Bool.false_eq_true, ↓reduceIte]
    have equal := matching.2
    rw [domain] at equal
    change (store i).bounds.NullEquivalent (namedModelBounds info input)
    simp only [namedModelBounds, dynamic, Bool.false_eq_true, ↓reduceIte]
    rw [← equal]
    exact Bounds.NullEquivalent.refl matching.1.bounds
  | true =>
    change (store i).bounds.NullEquivalent (namedModelBounds info input)
    have domain : cell.domain = .argument := by simp only [cell, TextCell.ofBinding, dynamic, ↓reduceIte]
    simpa only [namedModelBounds, dynamic, ↓reduceIte] using origins i cell selected domain

namespace MainPhysical
open MainWalk

/-- Replay the selected original declarations on an arbitrary bound store in
the still-unallocated header. The result retains every actual row evaluation,
source metadata and final named-object bound. -/
theorem SelectedDeclarations.headerBounds {file schema globals bits library header arguments option final rows checks}
    (selected : SelectedDeclarations file schema globals bits library header arguments option final rows checks)
    (valid : schema.Valid) (raw : Arguments.Runtime.Arguments) {before : Stores}
    (fit : header.facts.Fits (sourceMainInputs schema option raw) before)
    (empty : header.facts.texts = fun _ => none) (backing : BoundsStore) :
    let args := sourceMainInputs schema option raw
    let start : Stores := {before with texts := fun i => ⟨(before.texts i).bytes, backing i⟩}
    let p := originalMain file schema globals bits option library
    NamesBoundsValid final.parser.names ∧ final.parser.names.length ≤ maxBindings ∧
      ∃ after, executeDeclarations args start rows = some after ∧ final.facts.Fits args after ∧
        Trace p.context args header.facts start rows final.facts after ∧
        Bindings.Fits final.parser.names.shape args.input (fun i => (after.texts i).bytes) ∧
        (TextStore.bounds after.texts).Compatible final.parser.names args.input := by
  let args := sourceMainInputs schema option raw
  let start : Stores := {before with texts := fun i => ⟨(before.texts i).bytes, backing i⟩}
  have startFit : header.facts.Fits args start :=
    {fit with texts := by rw [empty]; intro _ _ absent; cases absent}
  have initial : header.facts.texts.DynamicBounds args.input start.texts := by
    rw [empty]
    intro _ _ absent
    cases absent
  have reached := selected.replay raw startFit
  obtain ⟨after, ran, fitted, _, trace⟩ := reached.objects.execution
  have names := reached.objects.prefixAtBegin.texts
  have strings := fitted.texts
  have origins := trace.dynamicBounds (sourceMainInputs_fit valid globals bits option raw) reached.objects.formed startFit initial
  rw [names.names] at strings origins
  have bytes := strings.shape
  rw [(TextNames.ofBindings_describes names.metadata).shape_eq] at bytes
  exact ⟨names.metadata, names.count, after, ran, fitted, trace, bytes, compatible strings origins⟩

end MainPhysical
end Silver.ScalarFunctions.Initializers
