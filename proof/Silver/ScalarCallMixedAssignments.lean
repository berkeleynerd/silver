module

public import Silver.ApplicationScanReads

public import Silver.ScalarCallReachedDepth
public import Silver.PredicateBasicReadings
public import Silver.ApplicationPackageTypes

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Assignments
open Predicate PackageBindings ScalarReadEffects ApplicationPackages

/-- One RHS for each destination kind. A whole call is the `.call` operand of
that RHS, with its actual occurrence table in the same parsed result. -/
inductive Rhs where
  | integer (value : CheckedInteger)
  | boolean (value : ConditionReading)

def Rhs.after : Rhs → Nat
  | .integer v => v.original.after
  | .boolean v => v.original.after

def Rhs.expression : Rhs → ReadExpression
  | .integer v => (v.original.input ExpressionActual.integer).value
  | .boolean v => (v.original.input ExpressionActual.boolean).value

def Rhs.callResult : Rhs → CallResult
  | .integer v => ⟨v.original.after, .integer, v.bounds⟩
  | .boolean v => ⟨v.original.after, .boolean, .empty⟩

/-- Target dispatch after the preceding statement keywords. Native `Basic_Body`
selects an Integer name, then an array in an impure context, then a Boolean.
The array arm is handled by its own statement reader. -/
def read (file : OriginalFile) (ctx : ParseContext) (r : ReachedReaders file.prefixBytes)
    (model : ActiveFlow → Flow) (bodies : Bodies) (scan : BodyScan) : Option Rhs :=
  let start := scalarAssignmentStart file.prefixBytes scan
  if scalarTarget file.prefixBytes ctx scan.position ≠ 0 then
    (checkInteger (r.integer .allElements scan.facts) (callerAt ctx) bodies start (model scan.facts)).map Rhs.integer
  else if ctx.pure = false ∧ arrayTarget file.prefixBytes ctx scan.position ≠ 0 then none
  else if booleanTarget file.prefixBytes ctx scan.position ≠ 0 then
    ((r.condition .allElements).read scan.facts start).map Rhs.boolean
  else none

inductive At (file : OriginalFile) (ctx : ParseContext) (r : ReachedReaders file.prefixBytes)
    (model : ActiveFlow → Flow) (bodies : Bodies) (scan : BodyScan) : Rhs → Prop
  | integer {p b} : scalarTarget file.prefixBytes ctx scan.position ≠ 0 →
      (r.integer .allElements scan.facts).At (scalarAssignmentStart file.prefixBytes scan) p →
      p.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) p.value.entries bodies) (model scan.facts) = some b →
      At file ctx r model bodies scan (.integer ⟨p, b⟩)
  | boolean {p} : scalarTarget file.prefixBytes ctx scan.position = 0 →
      (¬(ctx.pure = false ∧ arrayTarget file.prefixBytes ctx scan.position ≠ 0)) →
      booleanTarget file.prefixBytes ctx scan.position ≠ 0 →
      (r.condition .allElements).At scan.facts (scalarAssignmentStart file.prefixBytes scan) p →
      At file ctx r model bodies scan (.boolean p)

theorem read_iff {file ctx r model bodies scan rhs} (bounded : scalarAssignmentStart file.prefixBytes scan ≤ file.prefixBytes.length + 1) :
    read file ctx r model bodies scan = some rhs ↔ At file ctx r model bodies scan rhs := by
  constructor
  · intro found
    unfold read at found
    dsimp only at found
    split at found
    · rename_i target
      obtain ⟨v, checked, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨p, original, rest⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨b, inferred, done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      exact .integer target (((r.integer .allElements scan.facts).recognizes bounded).mp original) inferred
    · rename_i noScalar
      split at found
      · contradiction
      · rename_i noArray
        split at found
        · rename_i target
          obtain ⟨v, original, rfl⟩ := Option.map_eq_some_iff.mp found
          exact .boolean (Classical.not_not.mp noScalar) noArray target (((r.condition .allElements).recognizes bounded).mp original)
        · contradiction
  · intro source
    cases source with
    | integer target original inferred =>
      simp only [read, target, ne_eq, not_false_eq_true, ↓reduceIte, checkInteger,
        ((r.integer .allElements scan.facts).recognizes bounded).mpr original, Bind.bind, Option.bind, inferred, Option.map_some]
    | boolean noScalar noArray target original =>
      simp only [read, noScalar, ne_eq, not_true_eq_false, ↓reduceIte, noArray, target, not_false_eq_true,
        ((r.condition .allElements).recognizes bounded).mpr original, Option.map_some]

theorem At.unique {file ctx r model bodies scan a b} (bound : scalarAssignmentStart file.prefixBytes scan ≤ file.prefixBytes.length + 1)
    (one : At file ctx r model bodies scan a) (two : At file ctx r model bodies scan b) : a = b :=
  Option.some.inj (((read_iff bound).mpr one).symm.trans ((read_iff bound).mpr two))

def integerScan (ctx : ParseContext) (scan : BodyScan) (slot after : Nat) (bounds : Integer.Interval) : BodyScan :=
  let row := ScalarExpression.binding ctx.scalarNames slot
  if slot = 0 ∨ !row.mutable ∨ after ≤ scan.position ∨ bounds.isEmpty ∨
      bounds.lower < row.declaredBounds.lower ∨ bounds.upper > row.declaredBounds.upper then invalidBody scan
  else {scan with position := after, assigned := true, facts := scan.facts.replace slot bounds}

def booleanScan (ctx : ParseContext) (scan : BodyScan) (slot after : Nat) : BodyScan :=
  if slot = 0 ∨ !(BooleanBindings.binding ctx.booleanNames slot).mutable ∨ after ≤ scan.position then invalidBody scan
  else {scan with position := after, assigned := true}

/-- The previous whole-call transition checked the same target and declared
range as a typed Integer RHS, also on empty and inverted raw intervals. -/
theorem integerScan_call (ctx : ParseContext) (scan : BodyScan) {slot : Nat} (named : slot ≠ 0)
    (flag after : Nat) (bounds : Integer.Interval) :
    integerScan ctx scan slot after bounds = callAssignmentResult ctx scan slot flag ⟨after, .integer, bounds⟩ := by
  by_cases progress : after ≤ scan.position
  · simp [integerScan, callAssignmentResult, progress]
  · unfold integerScan callAssignmentResult
    dsimp only
    simp only [named, progress, ↓reduceIte, not_false_eq_true, false_or, ne_eq, not_true_eq_false,
      Integer.Interval.included, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    split <;> split <;> first | rfl | (exfalso; grind)

theorem booleanScan_call (ctx : ParseContext) (scan : BodyScan) (slot after : Nat) (bounds : Integer.Interval) :
    booleanScan ctx scan slot after = callAssignmentResult ctx scan 0 slot ⟨after, .boolean, bounds⟩ := by
  by_cases progress : after ≤ scan.position
  · simp [booleanScan, callAssignmentResult, progress]
  · simp only [booleanScan, callAssignmentResult, progress, ↓reduceIte, ne_eq, not_true_eq_false, or_false, and_true]
    split <;> split <;> first | rfl | (exfalso; grind)

def Rhs.scan (text : Source) (ctx : ParseContext) (input : BodyScan) : Rhs → BodyScan
  | .integer v => integerScan ctx input (scalarTarget text ctx input.position) v.original.after v.bounds
  | .boolean v => booleanScan ctx input (booleanTarget text ctx input.position) v.original.after

theorem At.projected_call {file ctx r model bodies scan rhs} (source : At file ctx r model bodies scan rhs) :
    rhs.scan file.prefixBytes ctx scan = callAssignmentResult ctx scan (scalarTarget file.prefixBytes ctx scan.position)
      (booleanTarget file.prefixBytes ctx scan.position) rhs.callResult := by
  cases source with
  | integer named _ _ => exact integerScan_call ctx scan named _ _ _
  | boolean noScalar _ _ _ => rw [noScalar]; exact booleanScan_call ctx scan _ _ _

def writeReads (text : Source) (ctx : ReadEffects.Context) (position : Nat) : Rhs → ReadEffect
  | .integer _ =>
    let row := ScalarExpression.binding ctx.names.scalarNames (scalarTarget text ctx.names position)
    ReadEffects.bindingRead {ctx with watch := none} ⟨row.first, row.after⟩ .integer false
  | .boolean _ =>
    let row := BooleanBindings.binding ctx.names.booleanNames (booleanTarget text ctx.names position)
    ReadEffects.bindingRead {ctx with watch := none} ⟨row.first, row.after⟩ .boolean false

/-- Body_Scan stores both complete fixed-capacity masks. Invalid_Body resets
them on failure. A successful Boolean assignment retains the incoming facts. -/
def Rhs.finish (text : Source) (ctx : ParseContext) (catalog : Visibility.Catalog) (input : ApplicationScan) (rhs : Rhs) : ApplicationScan :=
  let result := rhs.scan text ctx input.scan
  let effects : ReadEffects.Context := ⟨ctx, catalog, none⟩
  if result.position = 0 then {invalidApplication input with scan := result}
  else
    let written := input.withReadEffect (unionReads input.readEffect (ReadEffects.complete effects rhs.expression.term rhs.expression.nested))
    {written with
      scan := result
      writes := stateUnion input.writes (writeReads text effects input.scan.position rhs).stateReads}

theorem At.source_and_check {file ctx r model bodies scan rhs} (source : At file ctx r model bodies scan rhs)
    (valid : r.Valid ctx model bodies) (start : file.first ≤ scalarAssignmentStart file.prefixBytes scan)
    (bound : scalarAssignmentStart file.prefixBytes scan ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount scan.facts) (within : scan.facts.path.Bounded) :
    PayloadFacts file (callerAt ctx) (scalarAssignmentStart file.prefixBytes scan) ⟨rhs.after, rhs.expression⟩ ∧
      match rhs with
      | .integer v => v.original.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) v.original.value.entries bodies)
          (model scan.facts) = some v.bounds
      | .boolean v => v.original.value.term.analyze (callerAt ctx)
          (checkAt (expressionActualOps (callerAt ctx)) v.original.value.entries bodies) (model scan.facts) = some (outcomeFlows model v.result) := by
  cases source with
  | integer _ original check => exact ⟨valid.integer .allElements _ compatible within start bound original, check⟩
  | boolean _ _ _ original =>
    have value := valid.condition .allElements start bound compatible within original
    exact ⟨value.source, value.branches.checked⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Assignments
