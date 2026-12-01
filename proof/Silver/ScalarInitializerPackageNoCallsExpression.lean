module

public import Silver.ScalarInitializerPackageNoCallsPhases

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open ScalarExpression ScalarExpression.Native ScalarExpression.Native.OutputReader ScalarReadEffects
open ScalarExpression.Precedence

def scalarAtoms (text : Source) (names : ScalarExpression.Environment) (first after : Nat) : AtomReader Unit :=
  fun _ _ _ p => atom text p names first after false

def primaryValue (text : Source) (names : ScalarExpression.Environment) (first after p : Nat) : FullResult :=
  unobserved (summarizeIn names (ranges names) (fullPrimary text (scalarAtoms text names first after) () p))

def innerValue (text : Source) (names : ScalarExpression.Environment) (first after p : Nat) : FullResult :=
  unobserved (summarizeIn names (ranges names) (fullChild text (scalarAtoms text names first after) () p))

private theorem primary_span (text : Source) (names : ScalarExpression.Environment) (first after : Nat) :
    SourceBounds text (fun p v => fullPrimary text (scalarAtoms text names first after) () p = some v) :=
  readPrimary_bounds (fun _ _ bound found => atom_bounds bound found)
    (fun _ _ bound found => parseFuel_bounds bound found)

/-- The original group scan consumes all consecutive openings and runs both
operator tails while closing back out. Its inner read uses a fresh sign. -/
def readGroup (text : Source) (names : ScalarExpression.Environment) (first after p : Nat) (bound : p ≤ text.length + 1) : FullResult :=
  let primary := primaryValue text names first after
  group text (factor text primary) (term text primary) (innerValue text names first after) p bound

theorem readGroup_value (text : Source) (names : ScalarExpression.Environment) (first after p : Nat) (bound : p ≤ text.length + 1) :
    readGroup text names first after p bound =
      unobserved (closeResult text (innerValue text names first after p).toResult) := by
  let primary := primaryValue text names first after
  have quiet : NoReads primary := fun _ => rfl
  apply of_fields
  · exact group_summary (scalarLeafCalls text names first after) () names (ranges names) p bound primary
      (innerValue text names first after) (fun _ _ => rfl) rfl
  · exact group_reads (factor_reads quiet) (term_reads quiet) (fun _ => rfl) p bound

/-- Read_Primary dispatches to the actual nonlocal Read_Atom or Read_Group.
The total extension returns Invalid when an opening cursor is out of range. -/
def readPrimaryAt
    (user : Source → Predicate.ParseContext → Nat → Predicate.ActiveFlow → Visibility.Catalog →
      PackageBindings.ScalarKind → PackageBindings.NameSpan → ArrayReadMode → WatchedObject →
      ArrayBindings.InitializerCells.Storage → FullResult)
    (array : AtomSource.Frame → Source → Nat → Nat → FullResult) (text : Source) (names : ScalarExpression.Environment) (first after p : Nat) : FullResult :=
  let opened := symbol text p 40
  if opened = 0 then AtomSource.evaluate (AtomSource.modelCalls user array) (frame names first after) text p .allElements
  else if bound : opened ≤ text.length + 1 then readGroup text names first after opened bound
  else fullInvalid

theorem readPrimaryAt_value (user array) {text : Source} (valid : ValidText text)
    {names : ScalarExpression.Environment} (table : ValidEnvironment text names) {p first after : Nat} (bound : p ≤ text.length + 1)
    (mask : PackageBindings.validName ⟨1, text⟩ ⟨first, after⟩ = true) :
    readPrimaryAt user array text names first after p = primaryValue text names first after p := by
  unfold readPrimaryAt primaryValue fullPrimary readPrimary
  dsimp only
  split
  · rw [atom_original user array valid table bound mask, scalar_summary]
    rfl
  · rename_i opened
    rw [dite_eq_left (symbol_bounds bound opened).2, readGroup_value (bound := (symbol_bounds bound opened).2)]
    change unobserved (closeResult text (summarizeIn names (ranges names) _)) = _
    rw [close_group_summary]

private theorem readPrimaryAt_reads (user array) (text : Source) (names : ScalarExpression.Environment) (first after : Nat) :
    NoReads (readPrimaryAt user array text names first after) := by
  intro p
  unfold readPrimaryAt
  dsimp only
  split
  · rw [atom_branches]
    dsimp only
    repeat' first | rfl | split
  · split
    · rw [readGroup_value]; rfl
    · rfl

/-- The public Read_Integer_Expression result at a nonlocal declaration has
the original cursor, bounds, operand count and staticness, and empty effects.
This includes failed reads, grouped continuations and the direct signed minimum. -/
theorem readInteger_value (user array) {text : Source} (valid : ValidText text)
    {names : ScalarExpression.Environment} (table : ValidEnvironment text names) {p first after : Nat} (bound : p ≤ text.length + 1)
    (mask : PackageBindings.validName ⟨1, text⟩ ⟨first, after⟩ = true) (sign : Bool) :
    expression text (readPrimaryAt user array text names first after) p sign =
      unobserved (ScalarExpression.read text p names first after sign (elaborating := true)) := by
  apply of_fields
  · have parsed := expression_summary names (ranges names) (primary_span text names first after)
        (fun q within => congrArg FullResult.toResult (readPrimaryAt_value user array valid table within mask))
        p bound sign
    have ordinary : parseFuel (text.length + 1) text p names first after sign =
        readExpression text (fullPrimary text (scalarAtoms text names first after) ()) p sign :=
      fullReader_equation (scalarLeafCalls text names first after) () sign p
    rw [← ordinary] at parsed
    exact parsed.trans (scalar_summary names _).symm
  · exact expression_reads (readPrimaryAt_reads user array text names first after) p sign

end Silver.ScalarFunctions.Initializers.PackageNoCalls
