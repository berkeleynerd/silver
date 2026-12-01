module

public import Silver.ScalarExpressionFunctionPackageNativeTables
public import Silver.ApplicationPackageRoutineFrameContract

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed SourceBridge ApplicationPackages
open ApplicationPackageBodies ApplicationPackageFrames ApplicationPackageDeclarations ApplicationNative

/-- The formal slice required by the original Package_Catalog aspect. -/
def CatalogDomain (info : PackageBindings.Metadata) (item : PackageBindings.Routine) : Prop :=
  item.count = 0 ∨ (1 ≤ item.formalFirst ∧ item.formalFirst ≤ info.parameters.length ∧
    item.count ≤ info.parameters.length - item.formalFirst + 1)

theorem catalog_domain {info item} (allowed : formalRangeRejected info item = false) : CatalogDomain info item := by
  simp only [formalRangeRejected, decide_eq_false_iff_not] at allowed
  unfold CatalogDomain
  omega

/-- Whenever the original command prefix reaches the catalogue declaration,
its updated Info and Item satisfy the helper's precondition. The suffix may
subsequently fail. No success of the selected body is needed. -/
theorem prefix_catalog_domain (calls : CompletionCalls) (locals : ApplicationNative.Locals) :
    let out := ApplicationPackageCompletion.Native.prefixStep calls locals
    out.returned = true ∨ CatalogDomain (out.locals .metadata "info") (out.locals .routine "item") := by
  dsimp only [ApplicationPackageCompletion.Native.prefixStep]
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  rename_i rangeOk
  split <;> try exact Or.inl rfl
  apply Or.inr
  apply catalog_domain
  simpa +instances [ApplicationNative.Locals.set] using Bool.eq_false_iff.mpr rangeOk

private theorem outcomes (expression : RunExpression) (calls : OrdinaryCalls) (text : Source) (globals : ParserState)
    (info : PackageBindings.Metadata) :
    let out := run expression calls text globals info
    let h := packageHeader text globals info
    out.globals = invalidState ∨ ∃ arm, implementation.eval expression calls text globals h = some arm ∧ out = arm.install h globals := by
  dsimp only [run]
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  cases parsed : implementation.eval expression calls text globals (packageHeader text globals info) with
  | none => exact Or.inl rfl
  | some arm => exact Or.inr ⟨arm, rfl, rfl⟩

private theorem arm_bounded {text globals h expression calls arm}
    (parsed : implementation.eval expression calls text globals h = some arm)
    (expressionEnd : (expression text h.context h.frame.position (mark h) h.catalog).after ≤ text.length + 1)
    (semicolon : ∀ position, calls.primitives.takeToken text position (.symbol ";") ≤ text.length + 1) :
    arm.following ≤ text.length + 1 := by
  change (if selected text h then Arm.expression else .ordinary ordinaryTree).eval expression calls text globals h = some arm at parsed
  by_cases chosen : selected text h
  · rw [ite_eq_left chosen] at parsed
    change expressionResult globals _ = some arm at parsed
    unfold expressionResult at parsed
    split at parsed
    · contradiction
    · cases parsed
      exact expressionEnd
  · rw [ite_eq_right chosen] at parsed
    change ordinaryBody calls text globals h h.catalog = some arm at parsed
    obtain ⟨_, _, _, _, _, _, _, closed⟩ := ordinary_source parsed
    obtain ⟨_, _, stored⟩ := checkedEnding_source closed
    rw [stored]
    exact semicolon _

private theorem native_expression_bound (text : Source) (input : NativeInput.Calls) (result : FunctionTypeResult)
    (start : Nat) : (NativeBody.implementation.eval text input result start).after ≤ text.length + 1 := by
  dsimp only [NativeBody.implementation, NativeBody.Tree.eval]
  split
  · exact Nat.zero_le _
  · dsimp only [NativeBody.close]
    split
    · exact Nat.zero_le _
    · exact fixedAfter_result_bound text _ ";" false (by decide)

private theorem valid_at {text : Source} {globals : ParserState} {position : Nat}
    (valid : stateValid text globals = true) (bound : position ≤ text.length + 1) :
    stateValid text {globals with position} = true := by
  simp only [stateValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid ⊢
  exact ⟨bound, valid.2⟩

def sourceCalls (reader : BooleanElaboration.Native.Reader) (calls : OrdinaryCalls) : OrdinaryCalls :=
  {calls with primitives := declarationReaders reader calls.primitives}

/-- The complete declared Post for every initial valid Globals and every Info,
including failure after a signature write. The only cursor bound for either
arm comes from its actual final semicolon, independently of nested callbacks. -/
theorem original_contract (reader : BooleanElaboration.Native.Reader) (calls : OrdinaryCalls)
    (input : Source → ParseContext → Visibility.Catalog → NativeInput.Calls)
    (text : Source) (globals : ParserState) (info : PackageBindings.Metadata) (initial : stateValid text globals = true) :
    let expression : RunExpression := fun source ctx position result catalog =>
      NativeBody.implementation.eval source (input source ctx catalog) result (fixedAfter source position "(" false)
    let out := run expression (sourceCalls reader calls) text globals info
    stateValid text out.globals = true ∧
      (out.globals.position = 0 ∨ globals.position < out.globals.position ∧ info.completed < out.info.completed) := by
  let expression : RunExpression := fun source ctx position result catalog =>
    NativeBody.implementation.eval source (input source ctx catalog) result (fixedAfter source position "(" false)
  let physical := sourceCalls reader calls
  change stateValid text (run expression physical text globals info).globals = true ∧ _
  rcases outcomes expression physical text globals info with failed | ⟨arm, parsed, installed⟩
  · rw [failed]
    exact ⟨(ApplicationPackageRoutineFrame.invalid_reader_frame text).valid, Or.inl rfl⟩
  · rw [installed]
    have bounded := arm_bounded parsed (native_expression_bound text _ _ _)
      (fun pos => fixedAfter_result_bound text pos ";" false (by decide))
    exact ⟨valid_at initial bounded, Or.inr ⟨(arm_progress parsed).1, Nat.lt_succ_self _⟩⟩

/-- Instantiate the full-domain postcondition with the mixed expression
reader actually selected at this original package declaration. -/
theorem reached_contract {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata} (p : Prefix)
    (reader : BooleanElaboration.Native.Reader) (calls : OrdinaryCalls) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed) :
    let out := readAt file globals info p (sourceCalls reader calls) valid framed typed
    stateValid file.prefixBytes out.globals = true ∧
      (out.globals.position = 0 ∨ globals.position < out.globals.position ∧ info.completed < out.info.completed) := by
  let h := packageHeader file.prefixBytes globals info
  let frame := packageHeader_frame valid framed typed
  let source : Source → ParseContext → Visibility.Catalog → NativeInput.Calls := fun _ ctx catalog =>
    let facts := ActiveFlow.initial ctx.scalarNames (initialFacts ctx.hasArguments)
    let bodies := p.bodies (initialState h.signature.info.stateSchema)
    let lengths := reachedInherited file.prefixBytes h.context [] valid frame.native.base.2.1
    NativeInput.callsAt file ctx catalog NativeInput.ordinary facts ctx.flow bodies lengths
  exact original_contract reader calls source file.prefixBytes globals info framed.valid

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
