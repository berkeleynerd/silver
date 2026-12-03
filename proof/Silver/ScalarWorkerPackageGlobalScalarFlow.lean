module

public import Silver.ScalarWorkerPackageGlobalOperands
public import Silver.ScalarWorkerPackageGlobalNames

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarExpression ScalarExpression.Native OutputReader FlatReader ScalarReadEffects
open PackageBindings ArrayBindings.InitializerCells

/-- The condition's ordinary input adds no name mask. For comparison on an
array-free global frame, erase the execution-context mask and use empty
backing; all scalar bounds still come from the original reached flow. -/
private def withoutMask (f : FlatReader.Frame) : FlatReader.Frame :=
  {f with execContext := {f.execContext with maskFirst := 0, maskAfter := 0}, initials := ofList []}

private def MissesScalars (f : FlatReader.Frame) (text : Source) : Prop :=
  ∀ q, q ≤ text.length + 1 →
    let r := QualifiedNames.read text q
    sameName ⟨1, text⟩ ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ (PackageNoCalls.head r) = true →
      ScalarExpression.lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter = 0

private theorem global_atom (user left right) {f : FlatReader.Frame} {text : Source}
    (ordinary : f.maskFirst = 0 ∧ f.maskAfter = 0) (empty : f.arrays = {})
    (role : f.catalog.role = .noUserCalls) (fresh : MissesScalars f text) (p : Nat)
    (bounded : p ≤ text.length + 1) (mode : ArrayReadMode) :
    AtomSource.evaluate (AtomSource.modelCalls user left) f text p mode =
      AtomSource.evaluate (AtomSource.modelCalls user right) (withoutMask f) text p mode := by
  rw [AtomSource.noCallBranches user left f text p mode role,
    AtomSource.noCallBranches user right (withoutMask f) text p mode role]
  let r := readReference text (skip text p)
  have unmapped (q : Nat) : ArrayAttributes.read text q f.names {} 0 0 false = ScalarExpression.invalid := by
    simp [ArrayAttributes.read, ArrayAttributes.parse, ArrayAttributes.selectedShape, ArrayBindings.lookup,
      ArrayBindings.lookupFrom, ArrayBindings.lookupType, ArrayBindings.lookupTypeFrom]
  have unused (s : NameSpan) : sameName ⟨1, text⟩ ⟨0, 0⟩ s = false := by simp [sameName, validName]
  have absent : ArrayBindings.lookup text [] r.first r.after = 0 := rfl
  have slot := fresh (skip text p) (skip_bounds text p bounded).2
  change sameName ⟨1, text⟩ ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ (PackageNoCalls.head r) = true →
    ScalarExpression.lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter = 0 at slot
  simp only [AtomSource.noCallAtom, AtomSource.masks, withoutMask, ordinary.1, ordinary.2,
    unused, Bool.false_or, show readReference text (skip text p) = r from rfl, empty, absent,
    ite_self, true_or, unmapped, ↓reduceIte]
  by_cases hidden : sameName ⟨1, text⟩ ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ (PackageNoCalls.head r) = true
  · simp only [hidden, slot hidden, ne_eq, not_true_eq_false, ↓reduceIte, ite_self]
    repeat' first | rfl | split
  · simp only [hidden]
    repeat' first | rfl | split

private theorem global_primary (user) {f : FlatReader.Frame} {text : Source}
    (ordinary : f.maskFirst = 0 ∧ f.maskAfter = 0) (empty : f.arrays = {}) (role : f.catalog.role = .noUserCalls)
    (fresh : MissesScalars f text) (p : Nat) (bounded : p ≤ text.length + 1) (mode : ArrayReadMode) :
    FlatReader.primary user f text mode p = FlatReader.primary user (withoutMask f) text mode p := by
  have users : UserCursor user f text := fun active => False.elim (active role)
  have cleared : UserCursor user (withoutMask f) text := fun active => False.elim (active role)
  have arrays : ArrayBindings.ValidTable text f.arrays := empty ▸ ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types _)
  rw [primary_body user users arrays bounded, primary_body user cleared arrays bounded]
  simp only [primaryStep]
  split
  · exact global_atom _ _ _ ordinary empty role fresh _ bounded mode
  · rename_i opened
    have advance := symbol_bounds bounded opened
    rw [groupAt_eq _ _ _ _ advance.2, groupAt_eq _ _ _ _ advance.2]
    apply (Matches.groupAt (e := true) (k := p + 1) ?_ _ advance.1 advance.2).same
    intro q reached limit
    exact ⟨global_primary user ordinary empty role fresh q limit mode,
      (primary_cursor user cleared arrays q mode limit).lower reached⟩
termination_by text.length + 1 - p
decreasing_by omega

private theorem global_read (user) {f : FlatReader.Frame} {text : Source} (ordinary : f.maskFirst = 0 ∧ f.maskAfter = 0)
    (empty : f.arrays = {}) (role : f.catalog.role = .noUserCalls) (fresh : MissesScalars f text)
    (p : Nat) (bounded : p ≤ text.length + 1) (sign : Bool) (mode : ArrayReadMode) :
    FlatReader.read user f text p sign mode = FlatReader.read user (withoutMask f) text p sign mode := by
  have cleared : UserCursor user (withoutMask f) text := fun active => False.elim (active role)
  have arrays : ArrayBindings.ValidTable text (withoutMask f).arrays :=
    empty ▸ ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types _)
  apply (Matches.expressionAt (e := true) (k := 0) ?_ p (Nat.zero_le _) bounded sign).same
  intro q _ limit
  exact ⟨global_primary user ordinary empty role fresh q limit mode,
    (primary_cursor user cleared arrays q mode limit).lower (Nat.zero_le _)⟩

private theorem original_names (names : ScalarExpression.Environment) (declarations : Nat) (facts : ActiveFlow)
    (stored : facts.values = names.map (·.bounds)) : ScalarMetadata.readingNames names declarations facts = names := by
  apply List.ext_getElem
  · exact ScalarMetadata.readingNames_length ..
  · intro i _ within
    have value : facts.values.getD i Integer.Interval.empty = names[i].bounds := by
      simp [stored, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within]
    simp only [ScalarMetadata.readingNames, List.getElem_ofFn, value, ScalarMetadata.readingBinding]
    split <;> rfl

/-- The inherited scalar reads the original declaration table throughout
a global condition whenever refinement retains its scalar bounds. The path
may change, for example after a short-circuit join. -/
theorem initial_scalar (text : Source) (s : ParserState) (p first last : Nat) (empty : s.arrayNames = {})
    (facts : ActiveFlow) (stored : facts.values = s.scalarNames.map (·.bounds)) :
    readScalarInFlow text (initializationContext s first last) p facts =
      ScalarExpression.read text p s.scalarNames (elaborating := true) := by
  have table : (initializationContext s first last).arrayTable = {} := by
    change s.arrayNames.table = {}
    rw [empty]
    rfl
  have names : (initializationContext s first last).readingNames facts = s.scalarNames :=
    original_names s.scalarNames _ facts stored
  unfold readScalarInFlow
  rw [table, names]
  exact table_read_empty text p s.scalarNames 0 0 true [] true .allElements

/-- On any valid flow reached inside a fresh global object's Boolean initializer,
Read_Scalar_In_Flow recovers the old four scalar fields, while using the current
worker, both native masks and the caller's real backing. This covers failure. -/
theorem condition_scalar (lib : PhysicalLibrary) {text : Source} (s : ParserState) (first last : Nat)
    (rows : PackageNoCalls.ScalarNames text s.scalarNames) (fresh : newNameAllowed text s first last false = true)
    (empty : s.arrayNames.table = {}) (cells : Storage) (facts : ActiveFlow) (p : Nat) (bound : p ≤ text.length + 1)
    (valid : (⟨text, initializerContext s first last, cells, PackageNoCalls.noFunctions, NativeInput.ordinary⟩ : Workers.Inputs).valid)
    (flow : Predicate.Native.ValidFlow (initializerContext s first last) facts) :
    let args : Workers.Inputs := ⟨text, initializerContext s first last, cells, PackageNoCalls.noFunctions, NativeInput.ordinary⟩
    (lib.integerAt args facts p).toResult =
      readScalarInFlow text args.context.model p facts := by
  let args : Workers.Inputs := ⟨text, initializerContext s first last, cells, PackageNoCalls.noFunctions, NativeInput.ordinary⟩
  let f := callFrame args facts
  change (lib.integer.expressionAt f text p true .allElements).toResult = _
  have role : f.catalog.role = .noUserCalls := rfl
  have tables : ArrayBindings.ValidTable text f.arrays := by
    change ArrayBindings.ValidTable text s.arrayNames.table
    rw [empty]
    exact ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types _)
  have users : UserCursor lib.user f text := fun active => False.elim (active role)
  have physical := physical_read lib.integer lib.user valid.1 tables users
    (lib.equations.integer args facts valid flow) (lib.contracts.integer args facts valid flow)
    (lib.contracts.loops args facts valid flow) bound true .allElements
  have free : MissesScalars f text := by
    intro q within r masked
    have spelling := newNameAllowed_span text s first last false fresh
    have forward : sameName ⟨1, text⟩ (PackageNoCalls.head r) ⟨first, last⟩ = true := by
      change sameName ⟨1, text⟩ ⟨(initializationContext s first last).maskFirst,
        (initializationContext s first last).maskAfter⟩ (PackageNoCalls.head r) = true at masked
      simp only [initializationContext, spelling.1, spelling.2, and_self, ↓reduceIte, sameName, Bool.and_eq_true] at masked
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨masked.1.2, masked.1.1⟩, equalName_symm masked.2⟩
    exact PackageNoCalls.hidden_scalar_absent rows fresh within forward
  have erased := global_read lib.user (f := f) ⟨rfl, rfl⟩ empty role free _ bound true .allElements
  have counted : facts.count = f.names.length := flow.2.compatible.count
  have names : ValidEnvironment text (AtomSource.projectedNames (withoutMask f)) := by
    change ValidEnvironment text (ScalarMetadata.readingNames f.names f.declarationCount (FlowReader.coveringFlow f.names facts))
    rw [FlowReader.covering_full counted]
    exact ScalarMetadata.readingNames_valid valid.2.1.2.2.1 counted flow.2.bounded
  have clean : TableFrame (withoutMask f) text [] :=
    ⟨valid.1, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, role, names, tables, by simp [ArrayBindings.ValidInitials], rfl⟩
  rw [physical, erased, read_unobserved lib.user clean rfl bound true .allElements]
  change FlowReader.read text p f.names facts f.declarationCount f.arrays 0 0 true [] true .allElements = _
  rw [FlowReader.read_in_flow counted]
  rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
