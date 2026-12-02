module

public import Silver.ScalarInitializerFlatProjection
public import Silver.ScalarInitializerPackageNoCallsReader
public import Silver.ScalarExpressionNativeTableStep

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open Precedence

abbrev Frame := AtomSource.Frame

abbrev Primary := Frame → Source → ArrayReadMode → Nat → FullResult

abbrev UserCall := Source → Predicate.ParseContext → Nat → Predicate.ActiveFlow → ScalarFunctions.Visibility.Catalog →
  PackageBindings.ScalarKind → PackageBindings.NameSpan → ArrayReadMode → ScalarReadEffects.WatchedObject →
  ArrayBindings.InitializerCells.Storage → FullResult

def integer (primary : Primary) (f : Frame) (text : Source) (p : Nat) (sign : Bool) (mode : ArrayReadMode) : FullResult :=
  expression text (primary f text mode) p sign

def atoms (f : Frame) (text : Source) : AtomReader ArrayReadMode :=
  fun _ => ArrayGrammar.tableAtom text (AtomSource.projectedNames f) f.arrays f.maskFirst f.maskAfter

def bounds (f : Frame) (values : ArrayBindings.Initials) : Integer.Ranges :=
  ArrayBindings.viewRanges f.arrays.items values f.elaborating (ranges (AtomSource.projectedNames f))

def primarySummary (f : Frame) (text : Source) (values : ArrayBindings.Initials) (mode : ArrayReadMode) (p : Nat) : Result :=
  summarizeIn (AtomSource.projectedNames f) (bounds f values) (fullPrimary text (atoms f text) mode p)

theorem primarySpan (f : Frame) (text : Source) (mode : ArrayReadMode) :
    SourceBounds text (fun p v => fullPrimary text (atoms f text) mode p = some v) := by
  let leaf := tableLeafCalls text (AtomSource.projectedNames f) f.arrays f.maskFirst f.maskAfter
  have children (m : ArrayReadMode) : SourceBounds text (fun p v => fullChild text (atoms f text) m p = some v) :=
    readNested_bounds leaf.bounds _ _ true
  exact readPrimary_bounds (leaf.bounds text.length _ children mode) (children mode)

theorem integer_summary {primary : Primary} {f : Frame} {text : Source} {values mode}
    (agrees : Agree text (fun q => (primary f text mode q).toResult) (primarySummary f text values mode))
    (p : Nat) (within : p ≤ text.length + 1) (sign : Bool) :
    (integer primary f text p sign mode).toResult =
      FlowReader.read text p f.names f.facts f.declarationCount f.arrays f.maskFirst f.maskAfter sign values f.elaborating mode := by
  rw [FlowReader.read_projected, ArrayGrammar.read, table_summary]
  exact (expression_summary _ _ (primarySpan f text mode) agrees p within sign).trans
    (congrArg (summarizeIn _ _) (fullReader_equation
      (tableLeafCalls text (AtomSource.projectedNames f) f.arrays f.maskFirst f.maskAfter) mode sign p).symm)

set_option backward.dsimp.instances true

private theorem skippedAtom (text : Source) (p : Nat) (names : Environment) (first after : Nat)
    (arrays : ArrayBindings.Table) (values : ArrayBindings.Initials) (elaborating : Bool) (mode : ArrayReadMode) :
    tableAtomStep (@tableReader) text p names first after false arrays values elaborating mode =
      tableAtomStep (@tableReader) text (skip text p) names first after false arrays values elaborating mode := by
  simp only [tableAtomStep, table_skip_idempotent, ArrayAttributes.read, ArrayAttributes.parse]

/-- The no-call atom enters the full grammar at its original cursor. The index
still uses the separate no-elements mode and the live physical read frame. -/
theorem atom_summary {f : Frame} {text : Source} (user : UserCall)
    (child : Frame → Source → Nat → Bool → ArrayReadMode → FullResult)
    (valid : ValidText text) (mask : ValidMask text f.maskFirst f.maskAfter)
    (inert : f.execContext.maskFirst = 0 ∨ (f.execContext.maskFirst = f.maskFirst ∧ f.execContext.maskAfter = f.maskAfter))
    (role : f.catalog.role = .noUserCalls) (names : ValidEnvironment text (AtomSource.projectedNames f))
    (metadata : ArrayBindings.ValidTable text f.arrays) {values : ArrayBindings.Initials} (initials : ArrayBindings.ValidInitials values)
    (physical : f.initials = ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton))
    {p : Nat} (within : p ≤ text.length + 1) (mode : ArrayReadMode)
    (index : ∀ q, p < q → q ≤ text.length + 1 → (child f text q true .noElements).toResult =
      FlowReader.read text q f.names f.facts f.declarationCount f.arrays f.maskFirst f.maskAfter true values f.elaborating .noElements) :
    (AtomSource.evaluate (AtomSource.modelCalls user (indexAt child)) f text p mode).toResult =
      summarizeIn (AtomSource.projectedNames f) (bounds f values)
        (atoms f text text.length (fullChild text (atoms f text)) mode p) := by
  have cap : f.names.length ≤ ArrayBindings.scalarLimit := by
    simpa only [AtomSource.projectedNames, Predicate.ScalarMetadata.readingNames_length, maxBindings, ArrayBindings.scalarLimit] using names.1
  rw [AtomSource.atom_singletons user child mode valid mask inert role cap within values physical index]
  change _ = summarizeIn _ _ (ArrayGrammar.tableAtom text _ _ _ _ _ mode p)
  unfold bounds
  rw [← table_summary]
  rw [skippedAtom]
  simp only [ArrayGrammar.tableAtom]
  by_cases outside : skip text p = 0 ∨ skip text p > text.length
  · simp only [tableAtomStep, table_skip_idempotent, outside, ↓reduceIte, ArrayGrammar.summarize]
  · simp only [outside, ↓reduceIte]
    apply tableAtomStep_correspondence names metadata initials (text.length + 1) (skip text p)
      _ _ false _ _ (by omega) (by omega) (table_skip_idempotent text p) (@tableReader)
    intro _ _ _
    rfl

end Silver.ScalarExpression.Native.OutputReader.FlatReader
