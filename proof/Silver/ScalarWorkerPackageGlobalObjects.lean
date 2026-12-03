module

public import Silver.ScalarWorkerPackageGlobalOperands
public import Silver.ScalarWorkerPackageCompletion

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ApplicationPackageDeclarations ApplicationPackageNames PackageObjectNative
open ApplicationPackageObjectRows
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

/-- The terminating semicolon bounds every global Object result even if a
raw input frame or an intermediate reader fails its caller's precondition. -/
theorem read_bound (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (admit : BooleanReader)
    (text : Source) (state : ParserState) (info : PackageBindings.Metadata) :
    (read w reader storage admit text state info).object.frame.position ≤ text.length + 1 := by
  rw [read, global_projection]
  let c := (calls w reader storage admit).base
  let bounded (out : ObjectResult) := out.frame.position ≤ text.length + 1
  have invalid : bounded invalidObject := Nat.zero_le _
  have finish (seed : ObjectResult) : bounded (finishObject c text state seed) := by
    dsimp only [finishObject]
    split
    · exact invalid
    · exact fixedAfter_result_bound _ _ ";" false (by decide)
  have boolean (first last constant : Nat) (seed : ObjectResult) :
      bounded (objectBoolean c text state first last constant false seed) := by
    dsimp only [objectBoolean, objectBooleanFinish, Bool.not_false, ↓reduceIte]
    repeat' first | exact invalid | apply finish | split
  have scalar (first last constant : Nat) (seed : ObjectResult) (range : ScalarConstraintResult) :
      bounded (objectScalar c text state first last constant false seed range) := by
    dsimp only [objectScalar]
    split
    · exact invalid
    · apply finish
  have initialized (first last constant : Nat) (seed : ObjectResult) (range : ScalarConstraintResult) :
      bounded (objectInitialized c text state first last constant false seed range) := by
    dsimp only [objectInitialized]
    repeat' first | exact invalid | apply scalar | apply boolean | split
  have typed (first last colon constant : Nat) (seed : ObjectResult) :
      bounded (objectTyped c text state info first last colon constant false seed) := by
    dsimp only [objectTyped]
    repeat' first | exact invalid | apply initialized | split
  change bounded (objectStep c text state info false)
  unfold objectStep objectNameStep
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' first | exact invalid | apply typed | split

private def values (c : ObjectCalls) (text : Source) (original : ParserState)
    (first last constant : Nat) (seed : ObjectResult) (range : ScalarConstraintResult) : ObjectResult :=
  if decide (seed.mark.kind = .integer) then objectScalar c text original first last constant false seed range
  else objectBoolean c text original first last constant false seed

attribute [local irreducible] skipAt nameAfter fixedAfter packageTypeAt scalarConstraintAt
  packageNameFresh newNameAllowed PackageBindings.validName hideName ScalarExpression.read

/-- The global Boolean branch uses the condition cursor only if the
independent static reader agrees and the terminating semicolon advances. -/
def acceptsCursor (text : Source) (position static after : Nat) : Prop :=
  after ≠ 0 ∧ static = after ∧ position < fixedAfter text after ";" false

private def booleanResult (reader : BooleanElaboration.Native.Reader) (text : Source)
    (original : ParserState) (first last constant : Nat) (seed : ObjectResult) (after : Nat) :=
  objectBoolean {modelObjectCalls reader with booleanInitializer := fun _ _ _ _ _ => after}
    text original first last constant false seed

private theorem rejected_cursor (reader : BooleanElaboration.Native.Reader) (text : Source)
    (original : ParserState) (first last constant : Nat) (seed : ObjectResult) (after : Nat)
    (reject : ¬ acceptsCursor text original.position (reader text seed.frame seed.initFirst).after after) :
    booleanResult reader text original first last constant seed after = invalidObject := by
  change (if decide (after = 0) || decide (seed.frame.booleanNames.length = BooleanBindings.maxBindings) then invalidObject
    else if decide ((reader text seed.frame seed.initFirst).after ≠ after) then invalidObject
    else objectBooleanFinish _ text original first last constant after false _) = invalidObject
  split
  · rfl
  · rename_i hasRoom
    split
    · rfl
    · rename_i matched
      have nonzero : after ≠ 0 := fun zero => hasRoom (by simp [zero])
      have equal : (reader text seed.frame seed.initFirst).after = after :=
        Classical.byContradiction (fun apart => matched (decide_eq_true apart))
      have short := Nat.le_of_not_gt (fun advanced => reject ⟨nonzero, equal, advanced⟩)
      change (if decide (fixedAfter text after ";" false ≤ original.position) then invalidObject else _) = invalidObject
      exact ite_eq_left (decide_eq_true short)

/-- Equality of complete records preserves rejection at each value, capacity,
static-Boolean and semicolon test. Only the scalar result and Boolean cursor
at the actual successful name/type prefix need comparing. -/
private theorem value_eq (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (actual model : BooleanReader)
    {text : Source} (size : ValidText text) (original : ParserState)
    (first last constant : Nat) (seed : ObjectResult) (range : ScalarConstraintResult)
    (frame : ReaderFrame text seed.frame) (span : ValidName text first last)
    (bound : ValidCursor text seed.initFirst)
    (same : let pass := acceptsCursor text original.position (reader text seed.frame seed.initFirst).after
      pass (actual text seed.frame seed.initFirst first last) ↔ pass (model text seed.frame seed.initFirst first last)) :
    values (calls lib.toPhysicalWorkers reader storage actual).base text original first last constant seed range =
      values (modelBase reader model) text original first last constant seed range := by
  dsimp only [values]
  split
  · have scalar := congrArg ScalarExpression.Native.FullResult.toResult
      (integer_result lib size frame.native.base.2.2.2.2.2.1 (.inr span) bound)
    exact congrArg (fun value => objectScalar
      {modelObjectCalls reader with scalar := fun _ _ _ _ _ => value}
      text original first last constant false seed range) scalar
  · let run := booleanResult reader text original first last constant seed
    let left := actual text seed.frame seed.initFirst first last
    let right := model text seed.frame seed.initFirst first last
    change run left = run right
    by_cases pass : acceptsCursor text original.position (reader text seed.frame seed.initFirst).after left
    · exact congrArg run (pass.2.1.symm.trans (same.mp pass).2.1)
    · exact (rejected_cursor reader text original first last constant seed left pass).trans
        (rejected_cursor reader text original first last constant seed right (fun h => pass (same.mpr h))).symm

private theorem initialized (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (actual model : BooleanReader)
    {text : Source} (size : ValidText text) (original : ParserState)
    (first last constant : Nat) (seed : ObjectResult) (range : ScalarConstraintResult)
    (frame : ReaderFrame text seed.frame) (span : ValidName text first last)
    (prior : range.after ≠ 0 → last ≤ range.after)
    (same : ∀ p, last < p → p ≤ text.length + 1 →
      let pass := acceptsCursor text original.position (reader text seed.frame p).after
      pass (actual text seed.frame p first last) ↔ pass (model text seed.frame p first last)) :
    objectInitialized (calls lib.toPhysicalWorkers reader storage actual).base text original first last constant false seed range =
      objectInitialized (modelBase reader model) text original first last constant false seed range := by
  let start := skipAt text (fixedAfter text range.after ":=" false)
  let value := {seed with mark := {seed.mark with bounds := range.bounds}, initFirst := start}
  change (if decide (start = 0) then invalidObject else values _ text original first last constant value range) =
    (if decide (start = 0) then invalidObject else values _ text original first last constant value range)
  split
  · rfl
  · rename_i present
    have window := initializer_start prior (show start ≠ 0 by simpa using present)
    exact value_eq lib reader storage actual model size original first last constant value range frame span window.2
      (same start window.1 window.2)

private theorem typed (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (actual model : BooleanReader)
    {text : Source} (size : ValidText text) (original : ParserState) (info : PackageBindings.Metadata)
    (first last colon constant : Nat) (seed : ObjectResult)
    (frame : ReaderFrame text seed.frame) (span : ValidName text first last)
    (prior : let pos := if decide (constant = 0) then colon else constant
      last ≤ pos ∧ pos ≤ text.length + 1)
    (same : ∀ p, last < p → p ≤ text.length + 1 →
      let pass := acceptsCursor text original.position (reader text seed.frame p).after
      pass (actual text seed.frame p first last) ↔ pass (model text seed.frame p first last)) :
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
    · rename_i present
      have window := type_window prior.2 (show mark.after ≠ 0 by simpa using present)
      have advanced := Nat.le_trans prior.1 (Nat.le_of_lt window.1)
      split
      · exact initialized lib reader storage actual model size original first last constant marked _ frame span
          (fun nonzero => Nat.le_trans advanced (constraint_window window.2 nonzero).1) same
      · exact initialized lib reader storage actual model size original first last constant marked _ frame span
          (fun _ => advanced) same

/-- The global name branch preserves all tables and changes only Hiding.
Rejected names and types return their complete original error result. -/
theorem read_equal (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (actual model : BooleanReader)
    {text : Source} (size : ValidText text) (state : ParserState) (frame : ReaderFrame text state)
    (info : PackageBindings.Metadata)
    (same : ∀ first last, ValidName text first last → state.position ≤ first →
      packageNameFresh text info ⟨first, last⟩ = true → newNameAllowed text state first last false = true →
      let frame := {state with «hiding» := hideName text state.hiding first last}
      ∀ p, last < p → p ≤ text.length + 1 →
      let pass := acceptsCursor text state.position (reader text frame p).after
      pass (actual text frame p first last) ↔ pass (model text frame p first last)) :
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
    · rename_i allowed
      have ok : PackageBindings.validName (metadataText text) name = true :=
        Bool.of_not_eq_false (fun missing => good (by simp [missing]))
      have span := (ApplicationPackageNames.Native.validName_domain ok).2
      have skipped := skipAt_advances text state.position frame.cursor (Nat.ne_of_gt span.1)
      have colonWindow := fixed_window (text := text) (spelling := ":") (word := false) (by decide)
        (show colon ≠ 0 from fun missing => good (by simp [missing]))
      have order : let pos := if decide (constant = 0) then colon else constant
          last ≤ pos ∧ pos ≤ text.length + 1 := by
        dsimp only
        split
        · exact ⟨Nat.le_of_lt colonWindow.1, colonWindow.2⟩
        · rename_i hasConstant
          have wordWindow := fixed_window (text := text) (spelling := "constant") (word := true) (by decide)
            (show constant ≠ 0 by simpa using hasConstant)
          exact ⟨Nat.le_of_lt (Nat.lt_trans colonWindow.1 wordWindow.1), wordWindow.2⟩
      exact typed lib reader storage actual model size state info first last colon constant seed (frame.hidden_name flags) span
        order (same _ _ span skipped (Bool.and_eq_true_iff.mp allowed).1 (Bool.and_eq_true_iff.mp allowed).2)
    · rfl

/-- For the masked Integer change both supported program forms can reuse the
unchanged Boolean slot; this also covers a rejecting declaration or prefix. -/
theorem integer_object (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) {text : Source} (size : ValidText text)
    (state : ParserState) (frame : ReaderFrame text state) (info : PackageBindings.Metadata) :
    read lib.toPhysicalWorkers reader storage booleanInitializerAfter text state info =
      ⟨objectStep (modelObjectCalls reader) text state info false, PackageBindings.emptyStateSet⟩ :=
  read_equal lib reader storage _ _ size state frame info (fun _ _ _ _ _ _ _ _ _ => Iff.rfl)

/-- Both actual value workers yield the complete current original-file
object execution, on every prefix where the global loop calls the object. -/
theorem physical_object (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) {file : OriginalFile} (original : file.Valid)
    (size : ValidText file.prefixBytes) (state : ParserState) (frame : ReaderFrame file.prefixBytes state)
    (start : file.first ≤ state.position) (empty : state.arrayNames.names = [])
    (info : PackageBindings.Metadata) (cells : Storage) :
    read lib.toPhysicalWorkers reader storage (flag lib.toPhysicalWorkers storage) file.prefixBytes state info =
      ⟨objectStep (modelBase reader (originalFlag file cells)) file.prefixBytes state info false,
        PackageBindings.emptyStateSet⟩ := by
  apply read_equal lib reader storage _ _ size state frame info
  intro first last span skipped _ _ s p advanced bounded
  have mask : (⟨(initializationContext s first last).maskFirst, (initializationContext s first last).maskAfter⟩ :
      Named.NameState).Valid file.prefixBytes := by
    simp only [initializationContext, span.1, span.2.1, and_self, ↓reduceIte]
    exact Or.inr span
  have read := condition_result lib s original size (frame.hidden_name _) empty
    (storage s).val (storage s).property cells p first last mask
    (Nat.le_trans start (Nat.le_trans skipped (Nat.le_of_lt (Nat.lt_trans span.2.1 advanced)))) bounded
  exact iff_of_eq (congrArg (fun value : ConditionResult × ScalarReadEffects.ReadEffect =>
    acceptsCursor file.prefixBytes state.position (reader file.prefixBytes s p).after value.1.after) read)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
end
