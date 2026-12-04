module

public import Silver.ScalarInitializerFlatReader

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open ScalarReadEffects
open ScalarFunctions.Initializers.PackageNoCalls (NoReads expression_reads factor_reads term_reads group_reads of_fields unobserved)

set_option backward.dsimp.instances true

private theorem index_quiet {prior : Primary} {f : Frame} {text : Source} (heads : NoReads (prior f text .noElements))
    (p target : Nat) : (indexAt (integer prior) f text p target).reads = noReads := by
  rw [indexAt, ArrayAtom.denotation]
  dsimp only [ArrayAtom.modelCalls]
  split
  · rfl
  · split
    · rfl
    · exact expression_reads heads _ true

/-- With no call catalogue and no watched object the native result has an
empty read effect on every path, including both failures and array indices.
This property uses neither a restriction on the two masks nor singleton cells. -/
theorem primary_quiet (user : UserCall) {f : Frame} (role : f.catalog.role = .noUserCalls) (watch : f.watch = none)
    (text : Source) (p : Nat) (mode : ArrayReadMode) : (primary user f text mode p).reads = noReads := by
  let prior : Primary := fun other source m q =>
    if source.length + 1 - q < text.length + 1 - p then primary user other source m q else fullInvalid
  have quiet (m : ArrayReadMode) : NoReads (prior f text m) := by
    intro q
    unfold prior
    split
    · exact primary_quiet user role watch text q m
    · rfl
  rw [primary]
  change (primaryStep user prior f text mode p).reads = noReads
  unfold primaryStep
  dsimp only
  split
  · rw [AtomSource.noCallBranches _ _ _ _ _ _ role]
    simp only [AtomSource.noCallAtom]
    repeat' first | rfl | exact index_quiet (quiet .noElements) _ _ | split
    simp [OutputReadEffects.binding_denotation, role, watch, noReads]
  · rename_i opened
    obtain ⟨_, good, _, closing⟩ := symbolAt_iff.mpr ⟨rfl, opened⟩
    have within : symbol text p 40 ≤ text.length + 1 := by omega
    rw [groupAt_eq _ _ _ _ within]
    exact group_reads (factor_reads (quiet mode)) (term_reads (quiet mode)) (fun q => expression_reads (quiet mode) q true) _ within
termination_by text.length + 1 - p
decreasing_by assumption

theorem read_quiet (user : UserCall) {f : Frame} (role : f.catalog.role = .noUserCalls) (watch : f.watch = none)
    (text : Source) (p : Nat) (sign : Bool) (mode : ArrayReadMode) : (read user f text p sign mode).reads = noReads :=
  expression_reads (fun q => primary_quiet user role watch text q mode) p sign

theorem read_unobserved (user : UserCall) {f : Frame} {text : Source} {values : ArrayBindings.Initials}
    (domain : TableFrame f text values) (watch : f.watch = none) {p : Nat} (within : p ≤ text.length + 1)
    (sign : Bool) (mode : ArrayReadMode) :
    read user f text p sign mode = unobserved
      (FlowReader.read text p f.names f.facts f.declarationCount f.arrays f.maskFirst f.maskAfter sign values f.elaborating mode) :=
  of_fields (read_singletons user domain within sign mode) (read_quiet user domain.role watch text p sign mode)

/-- The omitted arguments of Read_Integer_Expression are No_Scalar_Flow,
a zero declaration count, No_Body_Context, No_Functions and No_Watched_Object. -/
def defaultFrame (names : Environment) (first after : Nat) (arrays : ArrayBindings.Table)
    (cells : ArrayBindings.InitializerCells.Storage) (elaborating : Bool) : Frame :=
  {ScalarFunctions.Initializers.PackageNoCalls.frame names first after with
    arrays := arrays, initials := cells, elaborating := elaborating}

theorem projected_empty {f : Frame} (empty : f.facts.count = 0) : AtomSource.projectedNames f = f.names := by
  apply List.ext_getElem
  · exact Predicate.ScalarMetadata.readingNames_length _ _ _
  · intro i leftBound rightBound
    have selected := FlowReader.projected_binding f.names f.facts f.declarationCount (i + 1) (Nat.zero_lt_succ _) rightBound
    change binding (AtomSource.projectedNames f) (i + 1) = FlowReader.bindingAt _ _ _ _ at selected
    simpa only [FlowReader.bindingAt, empty, show ¬ i + 1 ≤ 0 by omega, ↓reduceIte, binding, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem leftBound, List.getElem?_eq_getElem rightBound,
      Option.getD_some] using selected

theorem defaultFrame_domain {text : Source} {names : Environment} {first after : Nat}
    (valid : ValidText text) (table : ValidEnvironment text names) (mask : ValidMask text first after)
    {arrays : ArrayBindings.Table} (metadata : ArrayBindings.ValidTable text arrays)
    {values : ArrayBindings.Initials} (initials : ArrayBindings.ValidInitials values) (elaborating : Bool) :
    TableFrame (defaultFrame names first after arrays
      (ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton)) elaborating) text values := by
  let f := defaultFrame names first after arrays (ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton)) elaborating
  have empty : f.facts.count = 0 := rfl
  have projected : ValidEnvironment text (AtomSource.projectedNames f) := by rw [projected_empty empty]; exact table
  exact ⟨valid, mask, Or.inl rfl, rfl, projected, metadata, initials, rfl⟩

/-- The existing table reader is recovered when a default-frame caller supplies
ordinary initializer values. All array modes and sign choices are retained. -/
theorem default_table (user : UserCall) {text : Source} {names : Environment} {first after p : Nat}
    (valid : ValidText text) (table : ValidEnvironment text names) (mask : ValidMask text first after)
    {arrays : ArrayBindings.Table} (metadata : ArrayBindings.ValidTable text arrays)
    {values : ArrayBindings.Initials} (initials : ArrayBindings.ValidInitials values) (elaborating sign : Bool)
    (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    read user (defaultFrame names first after arrays (ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton))
        elaborating) text p sign mode = unobserved
      (ArrayGrammar.read text p names arrays first after sign values elaborating mode) := by
  have domain := defaultFrame_domain valid table mask metadata initials elaborating
  rw [read_unobserved user domain rfl within sign mode, FlowReader.read_no_flow (by rfl)]
  rfl

theorem default_scalar (user : UserCall) {text : Source} {names : Environment} {first after p : Nat}
    (valid : ValidText text) (table : ValidEnvironment text names) (mask : ValidMask text first after)
    (elaborating sign : Bool) (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    read user (defaultFrame names first after {} (fun _ => Integer.Interval.singleton 0) elaborating) text p sign mode =
      unobserved (ScalarExpression.read text p names first after sign) := by
  have tableEmpty : ArrayBindings.ValidTable text {} := ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types text)
  have noValues : ArrayBindings.ValidInitials [] := by simp [ArrayBindings.ValidInitials]
  have got := default_table user valid table mask tableEmpty noValues elaborating sign mode within
  rw [table_read_empty] at got
  exact got

end Silver.ScalarExpression.Native.OutputReader.FlatReader
