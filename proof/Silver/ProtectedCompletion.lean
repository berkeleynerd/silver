module

public import Silver.ProtectedBodyCompletions
public import Silver.ScalarExpressionFunctionPackageOrdinaryNative
public import Silver.ApplicationPackageDeclarationsSignatureStates

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ApplicationPackageDeclarations

/-- The same scalar readers serve ordinary expressions and actuals. A getter
is available only through its own complete-assignment entry point. -/
structure Calls where
  ordinary : OrdinaryCalls
  getter : Source → ParseContext → Nat → ActiveFlow → Visibility.Catalog →
    FunctionBindings.ScalarKind → ScalarExpression.Native.FullResult

structure OutputValue where
  after : Nat
  reads : ScalarReadEffects.ReadEffect
  acquired : Bool

/-- A successful getter commits its own full result interval. A rejected
interval cannot fall back to an ordinary expression. Every invocation of this
function performs its own call to the getter reader at the current cursor. -/
def outputValue (c : Calls) (text : Source) (context : ParseContext)
    (catalog : Visibility.Catalog) (position : Nat) (formal : Formal) : Option OutputValue :=
  let facts := c.ordinary.primitives.initialFlow context
  let getter := c.getter text context position facts catalog formal.kind
  if getter.after ≠ 0 then
    if formal.kind = .integer ∧ (getter.bounds.isEmpty = true ∨ getter.bounds.included formal.bounds ≠ true) then none
    else some ⟨getter.after, getter.reads, true⟩
  else
    let value := c.ordinary.input text context position facts catalog
      ⟨formal.bodyName.first, formal.bodyName.after, formal.kind, formal.bounds, 0⟩ NativeInput.ordinary []
    some ⟨value.after, value.reads, false⟩

def outputState (c : Calls) (text : Source) (catalog : Visibility.Catalog)
    (formal : Formal) (state : InitializationFrame) : Option InitializationFrame :=
  if formal.mode ≠ .output then some state else
  if !c.ordinary.primitives.validName text formal.bodyName then none else
    let first := c.ordinary.primitives.skipAt text state.frame.position
    let last := c.ordinary.primitives.nameAfter text first
    if !c.ordinary.primitives.sameName text ⟨first, last⟩ formal.bodyName then none else do
      let position := c.ordinary.primitives.takeToken text last (.symbol ":=")
      let context := {c.ordinary.primitives.contextOf ⟨state.frame, false, false⟩ with declarationCount := 0}
      let value ← outputValue c text context catalog position formal
      let following := c.ordinary.primitives.takeToken text value.after (.symbol ";")
      if following ≤ state.frame.position then none else
        some {state with
          frame := {state.frame with position := following}
          reads := stateUnion state.reads value.reads.stateReads
          initialized := true
          prefixCallees := unionCallees state.prefixCallees value.reads.directCallees
          prefixAcquires := state.prefixAcquires || value.acquired}

def installOutputs (c : Calls) (text : Source) (h : PackageHeader) (catalog : Visibility.Catalog)
    (start : InitializationFrame) : Option InitializationFrame := do
  if h.item.count = 0 then some start else
    let indices := formalIndices h.item
    let initialized ← indices.foldlM (fun state i => outputState c text catalog (h.signature.info.parameterAt i) state) start
    let frame ← appendOutputs c.ordinary.primitives text h.signature.info indices initialized.frame
    some {initialized with frame}

/-- The operation starts its analysis with all private cells and readable
formals at their declared domains. Its context and initial scan prohibit
ordinary effects and calls; the output prefix contributes its exact masks. -/
def input (c : Calls) (h : PackageHeader) (state : InitializationFrame) : ApplicationScan :=
  {scan := c.ordinary.primitives.bodyFor ⟨state.frame, state.initialized, false⟩ h.allowsEffects
   allowProcedureCalls := h.allowsEffects
   reads := state.reads
   directCallees := unionCallees state.frame.directCallees state.prefixCallees
   acquiresProtected := state.prefixAcquires}

def context (c : Calls) (h : PackageHeader) (state : InitializationFrame) : ParseContext :=
  completionContextOf c.ordinary.primitives state h.allowsEffects

def bodyScan (c : Calls) (text : Source) (h : PackageHeader) (state : InitializationFrame) : ApplicationScan :=
  c.ordinary.tail text (context c h state) (input c h state)
    (if h.item.kind = .function then .returnOnly else .endOnly)
    (decide (h.item.kind = .procedure) && !state.initialized) h.catalog {}

def checkedReturn (c : Calls) (text : Source) (h : PackageHeader)
    (ctx : ParseContext) (scanned : ApplicationScan) : Option ApplicationScan :=
  if scanned.scan.position = 0 then none else
  if h.item.kind = .function then
    let value := c.ordinary.returned text ctx scanned.scan (mark h) h.catalog
    let after := c.ordinary.primitives.takeToken text value.after (.symbol ";")
    if after = 0 ∨ scanned.writes ≠ emptyStateSet then none else
      some {scanned with
        scan := {scanned.scan with position := after}
        reads := stateUnion scanned.reads value.reads.stateReads
        watchedObject := scanned.watchedObject || value.reads.watchedObject
        queriesValidity := scanned.queriesValidity || value.reads.queriesValidity
        directCallees := unionCallees scanned.directCallees value.reads.directCallees}
  else some scanned

/-- Acquisition is an attribute of this completed body, separate from its
ordinary runtime summary. The expression arm preserves its incoming field,
including when this helper is called with malformed metadata. -/
structure Result where
  value : ArmResult
  acquiresProtected : Bool

def Result.routine (result : Result) (h : PackageHeader) : Routine :=
  {result.value.routine h with acquiresProtected := result.acquiresProtected}

def Result.install (result : Result) (h : PackageHeader) (globals : ParserState) : CompletionResult :=
  let info := {h.signature.info with directUses := match result.value.runtimeEffects with
    | none => h.signature.info.directUses
    | some effects => h.signature.info.directUses.union effects.directUses}
  ⟨{globals with position := result.value.following}, finishedInfo info h.index (result.routine h)⟩

def checkedEnding (c : Calls) (text : Source) (globals : ParserState) (h : PackageHeader)
    (scanned : ApplicationScan) : Option Result :=
  (PackageNative.checkedEnding c.ordinary text globals h scanned).map
    (fun value => ⟨{value with runtimeEffects :=
      if h.item.kind = .procedure ∧ h.inAction = true then some {} else value.runtimeEffects},
      scanned.acquiresProtected⟩)

inductive Tree
  | locals (next : Tree)
  | beginBody (next : Tree)
  | outputs (next : Tree)
  | valid (next : Tree)
  | statements

def Tree.eval (c : Calls) (text : Source) (globals : ParserState) (h : PackageHeader)
    (state : InitializationFrame) : Tree → Option Result
  | .locals next => (enteredLocals c.ordinary text h h.catalog state).bind (fun s => next.eval c text globals h s)
  | .beginBody next => next.eval c text globals h (begun c.ordinary text state)
  | .outputs next => (installOutputs c text h h.catalog state).bind (fun s => next.eval c text globals h s)
  | .valid next => if c.ordinary.primitives.validState text state.frame then next.eval c text globals h state else none
  | .statements => do
      let scanned := bodyScan c text h state
      let returned ← checkedReturn c text h (context c h state) scanned
      checkedEnding c text globals h returned

def tree : Tree := .locals (.beginBody (.outputs (.valid .statements)))

def ordinary (c : Calls) (text : Source) (globals : ParserState) (h : PackageHeader) : Option Result :=
  tree.eval c text globals h {frame := h.frame}

def expression (run : RunExpression) (text : Source) (globals : ParserState) (h : PackageHeader) : Option Result :=
  if h.inAction then none else
    let value := run text h.context h.frame.position (mark h) h.catalog
    (expressionResult globals value).map fun result => ⟨result, h.item.acquiresProtected⟩

def arm (run : RunExpression) (c : Calls) (text : Source) (globals : ParserState) (h : PackageHeader) : Option Result :=
  if selected text h then expression run text globals h else ordinary c text globals h

def run (expression : RunExpression) (c : Calls) (text : Source) (globals : ParserState)
    (before : Metadata) : CompletionResult :=
  let h := packageHeader text globals before
  if before.completed ≥ before.routines.length then completionFailed before else
  if h.signature.header.position = 0 then completionFailed h.signature.info else
  if formalRangeRejected h.signature.info h.item then completionFailed h.signature.info else
  if h.frame.position = 0 then completionFailed h.signature.info else
    match arm expression c text globals h with
    | none => completionFailed h.signature.info
    | some result => result.install h globals

theorem accepted_arm {expression c text globals before}
    (success : (run expression c text globals before).globals.position ≠ 0) :
    let h := packageHeader text globals before
    before.completed < before.routines.length ∧ h.signature.header.position ≠ 0 ∧
      formalRangeRejected h.signature.info h.item = false ∧ h.frame.position ≠ 0 ∧
      ∃ result, arm expression c text globals h = some result ∧
        run expression c text globals before = result.install h globals := by
  dsimp only
  dsimp only [run] at success ⊢
  split at success
  · exact False.elim (success rfl)
  · rename_i room
    rw [ite_eq_right room]
    split at success
    · exact False.elim (success rfl)
    · rename_i signed
      rw [ite_eq_right signed]
      split at success
      · exact False.elim (success rfl)
      · rename_i formals
        rw [ite_eq_right formals]
        split at success
        · exact False.elim (success rfl)
        · rename_i framed
          rw [ite_eq_right framed]
          refine ⟨Nat.lt_of_not_ge room, signed, Bool.eq_false_iff.mpr formals, framed, ?_⟩
          cases parsed : arm expression c text globals (packageHeader text globals before) with
          | none => rw [parsed] at success; exact False.elim (success rfl)
          | some result => exact ⟨result, rfl, rfl⟩

theorem ordinary_source {c text globals h result}
    (accepted : ordinary c text globals h = some result) :
    ∃ locals ready returned,
      enteredLocals c.ordinary text h h.catalog {frame := h.frame} = some locals ∧
      installOutputs c text h h.catalog (begun c.ordinary text locals) = some ready ∧
      c.ordinary.primitives.validState text ready.frame = true ∧
      checkedReturn c text h (context c h ready) (bodyScan c text h ready) = some returned ∧
      checkedEnding c text globals h returned = some result := by
  unfold ordinary tree at accepted
  simp only [Tree.eval] at accepted
  obtain ⟨locals, localRead, next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨ready, initialized, checked⟩ := Option.bind_eq_some_iff.mp next
  split at checked
  · rename_i valid
    obtain ⟨returned, read, ending⟩ := Option.bind_eq_some_iff.mp checked
    exact ⟨locals, ready, returned, localRead, initialized, valid, read, ending⟩
  · contradiction

/-- Every protected completion uses the block branch. The expression-function
source spelling is rejected before reading an expression or installing a row. -/
theorem action_block {expression c text globals before}
    (inside : (packageHeader text globals before).inAction = true)
    (success : (run expression c text globals before).globals.position ≠ 0) :
    let h := packageHeader text globals before
    ¬selected text h ∧ ∃ result, ordinary c text globals h = some result ∧
      run expression c text globals before = result.install h globals := by
  obtain ⟨_, _, _, _, result, parsed, installed⟩ := accepted_arm success
  unfold arm at parsed
  split at parsed
  · simp only [Completion.expression, inside, ↓reduceIte] at parsed
    contradiction
  · rename_i block
    exact ⟨block, result, parsed, installed⟩

theorem Result.installed_routine (result : Result) (h : PackageHeader) (globals : ParserState)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := result.install h globals
    out.info.routineAt out.info.completed = result.routine h := by
  change (h.signature.info.routines.set (h.index - 1) (result.routine h)).getD (h.index - 1) {} = result.routine h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self room, Option.getD_some]

/-- Success advances the actual shared completion ordinal once and preserves
the protected declaration count. These facts justify the original protected
while loop without restricting malformed or unused operation inputs. -/
theorem advances {expression c text globals before}
    (success : (run expression c text globals before).globals.position ≠ 0) :
    (run expression c text globals before).info.completed = before.completed + 1 ∧
      (run expression c text globals before).info.protectedRoutineCount = before.protectedRoutineCount := by
  obtain ⟨_, _, _, _, result, _, installed⟩ := accepted_arm success
  rw [installed]
  refine ⟨rfl, ?_⟩
  have kept := congrArg Metadata.protectedRoutineCount (readSignature_exec text globals before true).retains_fields
  change (readSignature text globals before true).info.protectedRoutineCount = before.protectedRoutineCount
  simpa only [SignatureStates.unchangedFields] using kept

def step (expression : RunExpression) (c : Calls) : BodyFrame.Step where
  read := run expression c
  advances _ _ _ success := advances success

theorem function_read_only {c text h ctx scanned returned}
    (kind : h.item.kind = .function)
    (read : checkedReturn c text h ctx scanned = some returned) : returned.writes = emptyStateSet := by
  simp only [checkedReturn, kind, ↓reduceIte] at read
  split at read
  · contradiction
  · split at read
    · contradiction
    · rename_i good
      cases read
      exact Classical.not_not.mp fun writes => good (.inr writes)

theorem stored_scan {c text globals h scanned result}
    (ending : checkedEnding c text globals h scanned = some result)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := result.install h globals
    (out.info.routineAt out.info.completed).directCallees = scanned.directCallees ∧
      (out.info.routineAt out.info.completed).acquiresProtected = scanned.acquiresProtected := by
  obtain ⟨value, read, same⟩ := Option.map_eq_some_iff.mp ending
  cases same
  dsimp only
  rw [Result.installed_routine _ _ _ room]
  obtain ⟨_, _, stored⟩ := PackageNative.checkedEnding_source read
  rw [stored]
  exact ⟨rfl, rfl⟩

end Silver.Packages.ProtectedObjects.Completion
