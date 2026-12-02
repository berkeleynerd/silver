module

public import Silver.ScalarInitializerFlatGrammar
public import Silver.ScalarInitializerFlatCursor

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open Precedence
open ScalarFunctions.Initializers.PackageNoCalls (groupCallbacks groupEntry)

def groupAt (prior : Primary) (f : Frame) (text : Source) (mode : ArrayReadMode) (p : Nat) : FullResult :=
  GroupSource.groupBody.eval (groupCallbacks (fun frame source => prior frame source mode)) f text (groupEntry p)

theorem groupAt_eq (prior : Primary) (f : Frame) (text : Source) (mode : ArrayReadMode)
    {p : Nat} (within : p ≤ text.length + 1) :
    groupAt prior f text mode p =
      group text (factor text (prior f text mode)) (term text (prior f text mode))
        (fun q => expression text (prior f text mode) q true) p within := by
  unfold groupAt
  exact GroupSource.group_model _ _ text (groupEntry p) _ _ within (dite_eq_left within) (fun _ _ => rfl)

/-- Interpret one primary dispatch with all the native call arguments available.
A subscript changes only the sign and array-read mode on the recursive expression.
A group keeps the array-read mode and starts the inner expression with a fresh sign. -/
def primaryStep (user : UserCall) (prior : Primary) (f : Frame) (text : Source) (mode : ArrayReadMode) (p : Nat) : FullResult :=
  let opened := symbol text p 40
  if opened = 0 then AtomSource.evaluate (AtomSource.modelCalls user (indexAt (integer prior))) f text p mode
  else groupAt prior f text mode opened

/-- Every recursive primary reached through an opening or an index starts
further into the same original text. The public unfolding theorem removes
the recursion guard at the physical calls. -/
def primary (user : UserCall) (f : Frame) (text : Source) (mode : ArrayReadMode) (p : Nat) : FullResult :=
  primaryStep user (fun other source m q =>
    if _h : source.length + 1 - q < text.length + 1 - p then primary user other source m q else fullInvalid) f text mode p
termination_by text.length + 1 - p

def read (user : UserCall) := integer (primary user)

def summary (f : Frame) (text : Source) (values : ArrayBindings.Initials) (mode : ArrayReadMode) (p : Nat) : FullResult :=
  ⟨primarySummary f text values mode p, ScalarReadEffects.noReads⟩

theorem summary_cursor (f : Frame) (text : Source) (values : ArrayBindings.Initials)
    (mode : ArrayReadMode) {p : Nat} (within : p ≤ text.length + 1) :
    CursorFrom text p (summary f text values mode p).after := by
  change CursorFrom _ _ (summarizeIn _ _ _).after
  cases parsed : fullPrimary text (atoms f text) mode p with
  | none => exact Or.inl rfl
  | some value =>
    rcases Silver.ScalarExpression.Native.summary_cursor (boundsAt := bounds f values) (AtomSource.projectedNames f) value with bad | ⟨kept, _⟩
    · rw [bad]; exact Or.inl rfl
    · rw [kept]; have span := primarySpan f text mode p value within parsed
      exact Or.inr ⟨Nat.le_of_lt span.1, span.2⟩

structure TableFrame (f : Frame) (text : Source) (values : ArrayBindings.Initials) : Prop where
  validText : ValidText text
  mask : ValidMask text f.maskFirst f.maskAfter
  inert : f.execContext.maskFirst = 0 ∨ (f.execContext.maskFirst = f.maskFirst ∧ f.execContext.maskAfter = f.maskAfter)
  role : f.catalog.role = .noUserCalls
  names : ValidEnvironment text (AtomSource.projectedNames f)
  arrays : ArrayBindings.ValidTable text f.arrays
  initials : ArrayBindings.ValidInitials values
  cells : f.initials = ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton)

private theorem group_summary_at (f : Frame) (text : Source) (values : ArrayBindings.Initials) (mode : ArrayReadMode)
    {p : Nat} (within : p ≤ text.length + 1) :
    (groupAt (fun frame source m => summary frame source values m) f text mode p).toResult =
      closeResult text (summarizeIn (AtomSource.projectedNames f) (bounds f values)
        (fullChild text (atoms f text) mode p)) := by
  rw [groupAt_eq _ _ _ _ within]
  apply group_summary (tableLeafCalls text (AtomSource.projectedNames f) f.arrays f.maskFirst f.maskAfter) mode _ _ _ within
  · exact fun _ _ => rfl
  · have opens := (openings_bounds text p 0 within).2.1
    have eq := integer_summary (primary := fun frame source m => summary frame source values m)
      (f := f) (mode := mode) (fun _ _ => rfl) _ opens true
    rw [FlowReader.read_projected, ArrayGrammar.read, table_summary] at eq
    exact eq

theorem primary_singletons (user : UserCall) {f : Frame} {text : Source} {values : ArrayBindings.Initials}
    (domain : TableFrame f text values) (p : Nat) (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    (primary user f text mode p).toResult = primarySummary f text values mode p := by
  let prior : Primary := fun other source m q =>
    if source.length + 1 - q < text.length + 1 - p then primary user other source m q else fullInvalid
  let expected : Primary := fun frame source m => summary frame source values m
  have later (m) : From false text (p + 1) (prior f text m) (expected f text m) := by
    intro q advanced bounded
    have h : text.length + 1 - q < text.length + 1 - p := by omega
    refine ⟨?_, ?_⟩
    · change (if _ then primary user f text m q else fullInvalid).toResult = _
      rw [ite_eq_left h]
      exact primary_singletons user domain q m bounded
    · rcases summary_cursor f text values m bounded with z | ⟨low, high⟩
      · exact Or.inl z
      · exact Or.inr ⟨Nat.le_trans advanced low, high⟩
  rw [primary]
  change (primaryStep user prior f text mode p).toResult = _
  unfold primaryStep primarySummary fullPrimary readPrimary
  dsimp only
  split
  · apply atom_summary user (integer prior) domain.validText domain.mask domain.inert domain.role
      domain.names domain.arrays domain.initials domain.cells within
    intro q advanced bounded
    have related := Matches.expressionAt (later .noElements) q advanced bounded true
    exact related.same.trans (integer_summary (primary := expected) (f := f) (values := values)
      (mode := .noElements) (fun _ _ => rfl) q bounded true)
  · rename_i opened
    have reach := symbol_bounds within opened
    have physical := Matches.groupAt (later mode) _ reach.1 reach.2
    have eq : (groupAt prior f text mode (symbol text p 40)).toResult = (groupAt expected f text mode (symbol text p 40)).toResult := by
      rw [groupAt_eq _ _ _ _ reach.2, groupAt_eq _ _ _ _ reach.2]
      exact physical.same
    rw [eq, group_summary_at _ _ _ _ reach.2, close_group_summary]
termination_by text.length + 1 - p
decreasing_by omega

/-- The publicly returned four value fields agree with the ordinary table reader
on the live flow, for either sign and all three array-read modes. -/
theorem read_singletons (user : UserCall) {f : Frame} {text : Source} {values : ArrayBindings.Initials}
    (domain : TableFrame f text values) {p : Nat} (within : p ≤ text.length + 1) (sign : Bool) (mode : ArrayReadMode) :
    (read user f text p sign mode).toResult =
      FlowReader.read text p f.names f.facts f.declarationCount f.arrays f.maskFirst f.maskAfter sign values f.elaborating mode :=
  integer_summary (fun q bounded => primary_singletons user domain q mode bounded) p within sign

end Silver.ScalarExpression.Native.OutputReader.FlatReader
