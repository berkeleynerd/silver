module

public import Silver.ScalarExpressionFunctionNativeBody
public import Silver.ApplicationPackageBodiesSourceShape

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed SourceBridge
open ApplicationPackageBodies ApplicationPackageDeclarations

/-- The ordinary procedure branch additionally writes the runtime summary.
The other branches retain that field and the unit's direct-use inventory.
Signature writes are retained even when a subsequent arm fails. -/
structure ArmResult where
  following : Nat
  reads : PackageBindings.StateSet
  writes : PackageBindings.StateSet
  assigned : Bool
  runtimeEffects : Option ProcedureBindings.EffectSummary := none
  directCallees : PackageBindings.RoutineSet := PackageBindings.emptyRoutineSet

def ArmResult.routine (a : ArmResult) (h : PackageHeader) : PackageBindings.Routine :=
  {h.item with
    bodyAfter := a.following
    mayRead := a.reads
    mayWrite := a.writes
    assigned := a.assigned
    directCallees := a.directCallees
    effectSummary := a.runtimeEffects.getD h.item.effectSummary}

def ArmResult.install (a : ArmResult) (h : PackageHeader) (globals : ParserState) : CompletionResult :=
  let info := {h.signature.info with directUses := match a.runtimeEffects with
    | none => h.signature.info.directUses
    | some effects => h.signature.info.directUses.union effects.directUses}
  ⟨{globals with position := a.following}, finishedInfo info h.index (a.routine h)⟩

theorem ArmResult.installed_routine (a : ArmResult) (h : PackageHeader) (globals : ParserState)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := a.install h globals
    out.info.routineAt out.info.completed = a.routine h := by
  change (h.signature.info.routines.set (h.index - 1) (a.routine h)).getD (h.index - 1) {} = a.routine h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self room, Option.getD_some]

def expressionResult (globals : ParserState) (v : NativeInput.Result) : Option ArmResult :=
  if v.after ≤ globals.position then none else
    some ⟨v.after, v.reads.stateReads, PackageBindings.emptyStateSet, false, none, v.reads.directCallees⟩

def complete (h : PackageHeader) (globals : ParserState) : Option ArmResult → CompletionResult
  | none => completionFailed h.signature.info
  | some a => a.install h globals

def RunExpression := Source → ParseContext → Nat → FunctionTypeResult → Visibility.Catalog → NativeInput.Result

def RunOrdinary := Source → ParserState → PackageHeader → Visibility.Catalog → Option ArmResult

def selected (text : Source) (h : PackageHeader) : Prop :=
  h.item.kind = .function ∧ fixedAfter text h.frame.position "(" false ≠ 0

instance (text : Source) (h : PackageHeader) : Decidable (selected text h) :=
  inferInstanceAs (Decidable (_ ∧ _))

def mark (h : PackageHeader) : FunctionTypeResult := ⟨0, h.item.resultKind, h.item.resultBounds, 0⟩

def dispatch (text : Source) (globals : ParserState) (before : PackageBindings.Metadata)
    (expression : RunExpression) (ordinary : RunOrdinary) : CompletionResult :=
  let h := packageHeader text globals before
  if before.completed ≥ before.routines.length then completionFailed before else
  if h.signature.header.position = 0 then completionFailed h.signature.info else
  if formalRangeRejected h.signature.info h.item then completionFailed h.signature.info else
  if h.frame.position = 0 then completionFailed h.signature.info else
  complete h globals (if selected text h then expressionResult globals
    (expression text h.context h.frame.position (mark h) h.catalog)
    else ordinary text globals h h.catalog)

theorem eligible_dispatch {text globals before expression ordinary}
    (eligible : (packageHeader text globals before).Eligible text before) :
    let h := packageHeader text globals before
    dispatch text globals before expression ordinary = complete h globals
      (expressionResult globals (expression text h.context h.frame.position (mark h) h.catalog)) := by
  obtain ⟨room, signed, formals, frame, kind, opening⟩ := eligible
  have chosen : selected text (packageHeader text globals before) := ⟨kind, opening⟩
  simp only [dispatch, Nat.not_le_of_gt room, signed, formals, Bool.false_eq_true, frame, chosen, ↓reduceIte]

private theorem expression_install (h : PackageHeader) (globals : ParserState) (after : Nat) (reads : ScalarReadEffects.ReadEffect) :
    ArmResult.install ⟨after, reads.stateReads, PackageBindings.emptyStateSet, false, none, reads.directCallees⟩ h globals =
      h.finish globals after reads := rfl

private theorem projected_some (h : PackageHeader) (body : CheckedBody) :
    NativeBody.projected ⟨h.context, h.catalog, none⟩ (some body) = ⟨body.after, h.bodyReads body⟩ := rfl

private theorem projected_finish (h : PackageHeader) (globals : ParserState) (answer : Option CheckedBody) :
    complete h globals (expressionResult globals (NativeBody.projected ⟨h.context, h.catalog, none⟩ answer)) =
      ((do let body ← answer
           if globals.position < body.after then some (h.finish globals body.after (h.bodyReads body))
           else none) : Option CompletionResult).getD (completionFailed h.signature.info) := by
  cases answer with
  | none =>
    simp only [NativeBody.projected, Option.map_none, Option.getD_none, expressionResult, NativeInput.invalid,
      Nat.zero_le, ↓reduceIte, complete, Option.bind_eq_bind, Option.bind_none]
  | some body =>
    rw [projected_some]
    simp only [expressionResult, Option.bind_eq_bind, Option.bind_some]
    by_cases progress : globals.position < body.after
    · simp only [Nat.not_le_of_gt progress, progress, ↓reduceIte, complete, Option.getD_some, expression_install]
    · simp only [Nat.le_of_not_gt progress, progress, ↓reduceIte, complete, Option.getD_none]


/-- For the selected original expression form the native in-out result equals
the checked declaration reader on every body, including either closing-token
failure. An ordinary body is never used to justify the expression branch. -/
theorem matched_dispatch {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {prior : Prefix} {expression : RunExpression} {ordinary : RunOrdinary} (original : file.Valid)
    (valid : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes globals)
    (typed : info.Typed) (started : file.first ≤ globals.position)
    (eligible : (packageHeader file.prefixBytes globals info).Eligible file.prefixBytes info)
    (physical : let h := packageHeader file.prefixBytes globals info
      expression file.prefixBytes h.context h.frame.position (mark h) h.catalog =
        NativeBody.runPackageBody h file prior valid (packageHeader_frame valid framed typed)) :
    let h := packageHeader file.prefixBytes globals info
    dispatch file.prefixBytes globals info expression ordinary =
      (readMatchedPackageCompletion file globals info prior valid framed typed).getD (completionFailed h.signature.info) := by
  let h := packageHeader file.prefixBytes globals info
  let entered := packageHeader_frame valid framed typed
  let readers := h.sourceReaders file prior valid entered
  obtain ⟨order, _, cursor, _⟩ := packageHeader_source eligible
  have fromHeader : file.first ≤ h.frame.position := cursor ▸ Nat.le_trans started (Nat.le_of_lt order.progress)
  rw [eligible_dispatch eligible, physical, NativeBody.package_body_record h prior original valid entered fromHeader, projected_finish]
  change _ = (((readPackage file (fun _ _ => readers) globals info prior).map
    (fun body => h.finish globals body.after (h.bodyReads body))).getD (completionFailed h.signature.info))
  unfold readPackage
  rw [ite_eq_left eligible]
  generalize (readBody readers (callerAt h.context) (prior.bodies (initialState h.signature.info.stateSchema))
    h.frame.position (initialFlow h.context) h.item.resultDomain) = answer
  cases answer with
  | none => rfl
  | some body =>
    by_cases progress : globals.position < body.after <;> simp only [Option.bind_eq_bind, Option.bind_some,
      progress, ↓reduceIte, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] <;> rfl

/-- The callback closes the ordinary input policy and the one inherited
grammar over the current original file and private declaration prefix. -/
noncomputable def reachedExpression (file : OriginalFile) (h : PackageHeader) (prior : Prefix)
    (_valid : ValidText file.prefixBytes) (_framed : ReaderFrame file.prefixBytes h.frame) : RunExpression :=
  fun text ctx position resultType catalog =>
    let facts := ActiveFlow.initial ctx.scalarNames (initialFacts ctx.hasArguments)
    let bodies := prior.bodies (initialState h.signature.info.stateSchema)
    let lengths := Initializers.initializerLengths file.prefixBytes ctx
    let calls := NativeInput.callsAt file ctx catalog NativeInput.ordinary facts ctx.flow bodies lengths
    NativeBody.implementation.eval text calls resultType (fixedAfter text position "(" false)

theorem reached_dispatch {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {prior : Prefix} {ordinary : RunOrdinary} (original : file.Valid)
    (valid : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes globals)
    (typed : info.Typed) (started : file.first ≤ globals.position)
    (eligible : (packageHeader file.prefixBytes globals info).Eligible file.prefixBytes info) :
    let h := packageHeader file.prefixBytes globals info
    let expression := reachedExpression file h prior valid (packageHeader_frame valid framed typed)
    dispatch file.prefixBytes globals info expression ordinary =
      (readMatchedPackageCompletion file globals info prior valid framed typed).getD (completionFailed h.signature.info) :=
  matched_dispatch original valid framed typed started eligible rfl

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
