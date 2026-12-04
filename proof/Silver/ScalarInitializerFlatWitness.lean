module

public import Silver.ScalarInitializerFlatDomains
public import Silver.ScalarInitializerFlatWorkers

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open Precedence TailContracts

set_option backward.dsimp.instances true
open ScalarFunctions.Initializers.PackageNoCalls (groupEntry groupCallbacks unobserved)

private theorem rightDomain {text : Source} {heads : Nat → FullResult} (base : ReaderDomain text heads) (level : Level) :
    ReaderDomain text (if level = .multiplying then factor text heads else term text heads) := by
  cases level
  · exact termDomain base
  · exact factorDomain base

/-- A default reader can receive any native Element_Array, including interval
cells at array headers and one-element associations. -/
theorem default_cells_contracts {text : Source} {names : Environment} {first after : Nat}
    {arrays : ArrayBindings.Table} {cells : ArrayBindings.InitializerCells.Storage} (valid : ValidText text)
    (named : ValidEnvironment text names) (mask : ValidMask text first after)
    (metadata : ArrayBindings.ValidTable text arrays) (typed : ArrayBindings.Native.StorageType cells)
    (elaborating : Bool) :
    FrameDomain text { names := [], dynamicFirst := 0, dynamicAfter := 0 }
      (defaultFrame names first after arrays cells elaborating) := by
  refine ⟨rfl, valid, named, mask, metadata, typed, Nat.zero_le _, FunctionBindings.valid_empty text,
    IntegerSubtypes.valid_empty text, Nat.zero_le _, ?_, Nat.zero_le _, ?_, PathFacts.Context.empty_bounded,
    Predicate.Native.Context.Typed.empty, ScalarFunctions.Visibility.FormalNamesTyped.empty, True.intro,
    fun allowed => False.elim (allowed rfl)⟩
  · change ({} : PackageBindings.Metadata).Typed
    simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  · intro i b present
    change (if i = 0 then none else ([] : List Integer.Interval)[i - 1]?) = some b at present
    simp at present

/-- Value-only call sites supply singleton intervals for their initializers. -/
theorem default_frame_contracts {text : Source} {names : Environment} {first after : Nat}
    {arrays : ArrayBindings.Table} {values : ArrayBindings.Initials} (valid : ValidText text)
    (named : ValidEnvironment text names) (mask : ValidMask text first after)
    (metadata : ArrayBindings.ValidTable text arrays) (initials : ArrayBindings.ValidInitials values)
    (elaborating : Bool) :
    FrameDomain text { names := [], dynamicFirst := 0, dynamicAfter := 0 }
      (defaultFrame names first after arrays
        (ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton)) elaborating) :=
  default_cells_contracts valid named mask metadata (ArrayBindings.Native.singletonStorage_typed initials) elaborating

theorem canonical_returns (user : UserCall) {f : Frame} {text : Source} (valid : ValidText text)
    (users : UserCursor user f text) (metadata : ArrayBindings.ValidTable text f.arrays)
    (m : ArrayReadMode) (base : ReaderDomain text (primary user f text m)) : Returns (canonical user) f text m where
  operand level p within := by cases level <;> first | exact termDomain base p within | exact factorDomain base p within
  signed p sign within := signedDomain valid base within sign
  integer p sign within := expressionDomain valid base within sign
  fold v level dv := (foldDomain (rightDomain base level) dv level).1
  operators v level dv := by
    rw [(canonical_refines user users metadata m).operators v level dv]
    exact tailDomain (rightDomain base level) dv level
  step v outer dv := stepDomain valid base dv outer

theorem canonical_bodies (user : UserCall) {f : Frame} {text : Source} (valid : ValidText text)
    (users : UserCursor user f text) (metadata : ArrayBindings.ValidTable text f.arrays)
    (m : ArrayReadMode) (base : ReaderDomain text (primary user f text m)) : BodyEquations (canonical user) user f text m where
  atom _ _ := rfl
  group p _ within := by
    simp only [canonical, groupAt, GroupSource.group_denotation, Physical.groups, groupEntry, groupCallbacks, groupLoop_eq]
    rfl
  primary p within := by
    rw [primary_denotation]
    exact primary_body user users metadata within m
  factor _ _ := by rw [factor_model]; rfl
  term p within := by
    rw [term_denotation]
    change term text _ p = _
    simp only [canonical, term, positionLocals, ↓reduceIte]
    rw [operatorWorker_eq .multiplying _ (fun q h => (factorDomain base q h).2) _ (factorDomain base p within).2]
  signed p sign _ := by
    rw [SignedSource.denotation]
    rfl
  integer p sign within := by
    rw [expression_denotation]
    change expression text _ p sign = _
    simp only [canonical, expression, positionLocals, reduceCtorEq, ↓reduceIte]
    rw [operatorWorker_eq .adding _ (fun q h => (termDomain base q h).2) _ (signedDomain valid base within sign).2]
  fold v level _ := by rw [fold_model]; cases level <;> rfl
  operatorModel v level dv := by
    rw [tailModel_denotation]
    exact tail_equation (fun q h => (rightDomain base level q h).2) dv.2
  step v outer dv := by
    rw [GroupSource.step_denotation]
    have closed := closeDomain valid dv
    have prod := tailDomain (factorDomain base) closed .multiplying
    simp only [canonical, Physical.groups, groupState, groupStep, ↓reduceIte, reduceCtorEq]
    rw [operatorWorker_eq .multiplying _ (fun q h => (factorDomain base q h).2) _ closed.2,
      operatorWorker_eq .adding _ (fun q h => (termDomain base q h).2) _ prod.2]
  groupModel v n _ _ := by
    symm
    exact GroupSource.tail_model _ _ _ _ _ _ (fun _ => rfl) (fun _ _ _ => rfl)

/-- A concrete realization of every physical helper is obtained at a default
call site. The executable loops and separately interpreted ghost recurrences
agree on arbitrary input records in the native result domain. -/
theorem default_witness (user : UserCall) {f : Frame} {text : Source} {values : ArrayBindings.Initials}
    (domain : TableFrame f text values) (watch : f.watch = none) :
    (∀ m, BodyEquations (canonical user) user f text m) ∧
      (∀ m, Returns (canonical user) f text m) ∧
      (∀ m, Refines ((canonical user).readers m) ((canonical user).groups m) f text) := by
  have calls : UserCursor user f text := by intro allowed; exact False.elim (allowed domain.role)
  have heads := defaultPrimaryDomain user domain watch
  exact ⟨fun m => canonical_bodies user domain.validText calls domain.arrays m (heads m),
    fun m => canonical_returns user domain.validText calls domain.arrays m (heads m),
    canonical_refines user calls domain.arrays⟩

/-- At the ordinary default call site, any implementation of the individual
source bodies and worker contracts returns exactly the table reader's result,
including its empty read effect. -/
theorem physical_default_table (a : Physical) (user : UserCall) {text : Source} {names : Environment} {first after p : Nat}
    (valid : ValidText text) (table : ValidEnvironment text names) (mask : ValidMask text first after)
    {arrays : ArrayBindings.Table} (metadata : ArrayBindings.ValidTable text arrays)
    {values : ArrayBindings.Initials} (initials : ArrayBindings.ValidInitials values) (elaborating sign : Bool)
    (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    let f := defaultFrame names first after arrays (ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton)) elaborating
    (∀ m, BodyEquations a user f text m) → (∀ m, Returns a f text m) →
    (∀ m, Refines (a.readers m) (a.groups m) f text) →
    a.expressionAt f text p sign mode = unobserved (ArrayGrammar.read text p names arrays first after sign values elaborating mode) := by
  intro f bodies returns workers
  have domain : TableFrame f text values := defaultFrame_domain valid table mask metadata initials elaborating
  have users : UserCursor user f text := by intro allowed; exact False.elim (allowed domain.role)
  exact (physical_read a user valid metadata users bodies returns workers within sign mode).trans
    (default_table user valid table mask metadata initials elaborating sign mode within)

end Silver.ScalarExpression.Native.OutputReader.FlatReader
