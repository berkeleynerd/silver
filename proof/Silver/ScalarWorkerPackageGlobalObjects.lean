module

public import Silver.ScalarWorkerPackageGlobalOperands
public import Silver.ScalarWorkerPackageCompletion

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ApplicationPackageDeclarations ApplicationPackageNames PackageObjectNative
open ArrayBindings.InitializerCells

abbrev BooleanReader := Source → ParserState → Nat → Nat → Nat → Nat

/-- Local slots belong to the selected workers as well. The nonlocal call
uses its explicit mask and the independent no-functions condition wrapper. -/
def calls (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader)
    (backing : PackageCompletion.ObjectStorage) (flag : BooleanReader) : PackageObjectNative.Calls :=
  {PackageCompletion.objectCalls w reader backing with
    base := {modelObjectCalls reader with
      scalar := fun text p names first after => (integer w text p names first after).toResult
      booleanInitializer := flag}}

def flag (w : PhysicalWorkers) (backing : PackageCompletion.ObjectStorage) : BooleanReader :=
  fun text state pos first after => (condition w text state (backing state).val pos first after).value.after

def originalFlag (file : OriginalFile) (cells : Storage) : BooleanReader :=
  fun text state pos first after =>
    (CatalogOperands.condition file text (initializationContext state first after) pos
      (booleanDeclarationFacts state) cells PackageNoCalls.noFunctions).1.after

def read (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (backing : PackageCompletion.ObjectStorage)
    (flag : BooleanReader) (text : Source) (frame : ParserState) (info : PackageBindings.Metadata) :
    PackageObjectNative.Result :=
  run (calls w reader backing flag) text frame info false PackageNoCalls.noFunctions

def modelBase (reader : BooleanElaboration.Native.Reader) (flag : BooleanReader) : ObjectCalls :=
  {modelObjectCalls reader with booleanInitializer := flag}

private def values (c : ObjectCalls) (text : Source) (original : ParserState)
    (first last constant : Nat) (seed : ObjectResult) (range : ScalarConstraintResult) : ObjectResult :=
  if decide (seed.mark.kind = .integer) then objectScalar c text original first last constant false seed range
  else objectBoolean c text original first last constant false seed

attribute [local irreducible] skipAt nameAfter fixedAfter packageTypeAt scalarConstraintAt
  packageNameFresh newNameAllowed PackageBindings.validName hideName ScalarExpression.read

/-- Equality of complete records preserves rejection at each value, capacity,
static-Boolean and semicolon test. Only the scalar result and Boolean cursor
at the actual successful name/type prefix need comparing. -/
private theorem value_eq (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (actual model : BooleanReader)
    {text : Source} (size : ValidText text) (original : ParserState)
    (first last constant : Nat) (seed : ObjectResult) (range : ScalarConstraintResult)
    (frame : ReaderFrame text seed.frame) (span : ValidName text first last)
    (bound : ValidCursor text seed.initFirst)
    (same : actual text seed.frame seed.initFirst first last = model text seed.frame seed.initFirst first last) :
    values (calls lib.toPhysicalWorkers reader storage actual).base text original first last constant seed range =
      values (modelBase reader model) text original first last constant seed range := by
  dsimp only [values]
  split
  · have scalar := congrArg ScalarExpression.Native.FullResult.toResult
      (integer_result lib size frame.native.base.2.2.2.2.2.1 (.inr span) bound)
    exact congrArg (fun value => objectScalar
      {modelObjectCalls reader with scalar := fun _ _ _ _ _ => value}
      text original first last constant false seed range) scalar
  · exact congrArg (fun after => objectBoolean
      {modelObjectCalls reader with booleanInitializer := fun _ _ _ _ _ => after}
      text original first last constant false seed) same

private theorem initialized (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (actual model : BooleanReader)
    {text : Source} (size : ValidText text) (original : ParserState)
    (first last constant : Nat) (seed : ObjectResult) (range : ScalarConstraintResult)
    (frame : ReaderFrame text seed.frame) (span : ValidName text first last)
    (same : ∀ p, p ≠ 0 → p ≤ text.length + 1 → actual text seed.frame p first last =
      model text seed.frame p first last) :
    objectInitialized (calls lib.toPhysicalWorkers reader storage actual).base text original first last constant false seed range =
      objectInitialized (modelBase reader model) text original first last constant false seed range := by
  let start := skipAt text (fixedAfter text range.after ":=" false)
  let value := {seed with mark := {seed.mark with bounds := range.bounds}, initFirst := start}
  change (if decide (start = 0) then invalidObject else values _ text original first last constant value range) =
    (if decide (start = 0) then invalidObject else values _ text original first last constant value range)
  split
  · rfl
  · rename_i present
    have limit : start ≤ text.length + 1 := model_skip_valid text _
      (fixedAfter_result_bound text range.after ":=" false (by decide))
    exact value_eq lib reader storage actual model size original first last constant value range frame span limit
      (same start (by simpa using present) limit)

private theorem typed (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (actual model : BooleanReader)
    {text : Source} (size : ValidText text) (original : ParserState) (info : PackageBindings.Metadata)
    (first last colon constant : Nat) (seed : ObjectResult)
    (frame : ReaderFrame text seed.frame) (span : ValidName text first last)
    (same : ∀ p, p ≠ 0 → p ≤ text.length + 1 → actual text seed.frame p first last =
      model text seed.frame p first last) :
    objectTyped (calls lib.toPhysicalWorkers reader storage actual).base text original info first last colon constant false seed =
      objectTyped (modelBase reader model) text original info first last colon constant false seed := by
  let mark := packageTypeAt text seed.frame info (if decide (constant = 0) then colon else constant)
  let marked := {seed with mark, constantObject := decide (constant ≠ 0)}
  let continuation (c : ObjectCalls) :=
    if decide (seed.frame.position = 0) then invalidObject else
    if decide (mark.after = 0) then invalidObject else
    if decide (mark.kind = .integer) then
      objectInitialized c text original first last constant false marked
        (scalarConstraintAt text mark.after seed.frame.scalarNames mark.bounds)
    else objectInitialized c text original first last constant false marked ⟨mark.after, mark.bounds⟩
  change continuation _ = continuation _
  dsimp only [continuation]
  split
  · rfl
  · split
    · rfl
    · split <;> exact initialized lib reader storage actual model size original first last constant marked _ frame span same

/-- The global name branch preserves all tables and changes only Hiding.
Rejected names and types return their complete original error result. -/
theorem read_equal (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (actual model : BooleanReader)
    {text : Source} (size : ValidText text) (state : ParserState) (frame : ReaderFrame text state)
    (info : PackageBindings.Metadata)
    (same : ∀ first last, ValidName text first last → ∀ flags p, p ≠ 0 → p ≤ text.length + 1 →
      actual text {state with «hiding» := flags} p first last = model text {state with «hiding» := flags} p first last) :
    read lib.toPhysicalWorkers reader storage actual text state info =
      ⟨objectStep (modelBase reader model) text state info false, PackageBindings.emptyStateSet⟩ := by
  let first := skipAt text state.position
  let last := nameAfter text first
  let name : PackageBindings.NameSpan := ⟨first, last⟩
  let colon := fixedAfter text last ":" false
  let constant := fixedAfter text colon "constant" true
  let flags := hideName text state.hiding first last
  let seed := {invalidObject with name, frame := {state with «hiding» := flags}}
  let enter (c : ObjectCalls) :=
    if !PackageBindings.validName (metadataText text) name || decide (colon = 0) then invalidObject else
    if packageNameFresh text info name && newNameAllowed text state first last false then
      objectTyped c text state info first last colon constant false seed
    else invalidObject
  rw [read, global_projection]
  apply congrArg (fun out => (⟨out, PackageBindings.emptyStateSet⟩ : PackageObjectNative.Result))
  change enter _ = enter _
  dsimp only [enter]
  split
  · rfl
  · rename_i good
    split
    · have ok : PackageBindings.validName (metadataText text) name = true :=
        Bool.of_not_eq_false (fun missing => good (by simp [missing]))
      have span := (ApplicationPackageNames.Native.validName_domain ok).2
      exact typed lib reader storage actual model size state info first last colon constant seed (frame.hidden_name flags) span
        (same _ _ span flags)
    · rfl

/-- For the masked Integer change both supported program forms can reuse the
unchanged Boolean slot; this also covers a rejecting declaration or prefix. -/
theorem integer_object (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) {text : Source} (size : ValidText text)
    (state : ParserState) (frame : ReaderFrame text state) (info : PackageBindings.Metadata) :
    read lib.toPhysicalWorkers reader storage booleanInitializerAfter text state info =
      ⟨objectStep (modelObjectCalls reader) text state info false, PackageBindings.emptyStateSet⟩ :=
  read_equal lib reader storage _ _ size state frame info (fun _ _ _ _ _ _ _ => rfl)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
end
