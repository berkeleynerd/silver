module

public import Silver.ScalarExpressionFunctionPackageNative

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate SourceBridge Occurrence Occurrence.Mixed
open ApplicationPackages ApplicationPackageBodies ApplicationPackageDeclarations

/-- The native parser state has a Literal_Position field. Its physical type
bounds every returned cursor, including rejected object reads. -/
structure NativeObject where
  result : ObjectResult
  reads : PackageBindings.StateSet
  cursor : result.frame.position ≤ maxSourceLength + 1

abbrev RunReturn := Source → ParseContext → BodyScan → FunctionTypeResult → Visibility.Catalog → NativeInput.Result

structure OrdinaryCalls where
  primitives : CompletionCalls
  object : Source → ParserState → PackageBindings.Metadata → Bool → Visibility.Catalog → NativeObject
  input : Source → ParseContext → Nat → ActiveFlow → Visibility.Catalog → FunctionBindings.Formal →
    NativeInput.Policy → ArrayBindings.Initials → NativeInput.Result
  tail : Source → ParseContext → ApplicationScan → BodyStop → Bool → Visibility.Catalog → ProcedureBindings.Metadata → ApplicationScan
  returned : RunReturn

def enteredLocals (c : OrdinaryCalls) (text : Source) (h : PackageHeader) (catalog : Visibility.Catalog)
    (state : InitializationFrame) : Option InitializationFrame :=
  if c.primitives.takeToken text state.frame.position (.word "begin") ≠ 0 then some state else
    let first := c.primitives.skipAt text state.frame.position
    let last := c.primitives.nameAfter text first
    if (formalIndices h.item).any (fun i => c.primitives.sameName text ⟨first, last⟩ (h.signature.info.parameterAt i).bodyName) then none else
      let object := c.object text state.frame h.signature.info true catalog
      if _advances : state.frame.position < object.result.frame.position then
        enteredLocals c text h catalog
          {state with frame := object.result.frame, reads := PackageBindings.stateUnion state.reads object.reads}
      else none
termination_by maxSourceLength + 1 - state.frame.position
decreasing_by
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le _advances object.cursor) _advances

/-- Changing the cursor during this first fold never introduces an output
formal. The second fold in ordinaryBody appends their bindings after every RHS. -/
def outputState (c : OrdinaryCalls) (text : Source) (catalog : Visibility.Catalog)
    (formal : PackageBindings.Formal) (state : InitializationFrame) : Option InitializationFrame :=
  if formal.mode ≠ .output then some state else
  if !c.primitives.validName text formal.bodyName then none else
    let first := c.primitives.skipAt text state.frame.position
    let last := c.primitives.nameAfter text first
    if !c.primitives.sameName text ⟨first, last⟩ formal.bodyName then none else
      let position := c.primitives.takeToken text last (.symbol ":=")
      let context := {c.primitives.contextOf ⟨state.frame, false, false⟩ with declarationCount := 0}
      let value := c.input text context position (c.primitives.initialFlow context) catalog
        ⟨formal.bodyName.first, formal.bodyName.after, formal.kind, formal.bounds, 0⟩ NativeInput.ordinary []
      let following := c.primitives.takeToken text value.after (.symbol ";")
      if following ≤ state.frame.position then none else
        let reads := PackageBindings.stateUnion state.reads value.reads.stateReads
        some {state with
          frame := {state.frame with position := following}
          reads
          initialized := true
          prefixCallees := PackageBindings.unionCallees state.prefixCallees value.reads.directCallees}

def checkedReturn (c : OrdinaryCalls) (text : Source) (catalog : Visibility.Catalog) (h : PackageHeader)
    (context : ParseContext) (scanned : ApplicationScan) : Option ApplicationScan :=
  if scanned.scan.position = 0 then none else
  if h.item.kind = .function then
    let value := c.returned text context scanned.scan (mark h) catalog
    let after := c.primitives.takeToken text value.after (.symbol ";")
    if after = 0 ∨ scanned.writes ≠ PackageBindings.emptyStateSet then none else
      let reads := PackageBindings.stateUnion scanned.reads value.reads.stateReads
      some {scanned with
        scan := {scanned.scan with position := after}
        reads := reads
        watchedObject := scanned.watchedObject || value.reads.watchedObject
        queriesValidity := scanned.queriesValidity || value.reads.queriesValidity
        directCallees := PackageBindings.unionCallees scanned.directCallees value.reads.directCallees}
  else some scanned

def checkedEnding (c : OrdinaryCalls) (text : Source) (globals : ParserState) (h : PackageHeader)
    (scanned : ApplicationScan) : Option ArmResult :=
  let first := c.primitives.skipAt text (c.primitives.takeToken text scanned.scan.position (.word "end"))
  let last := c.primitives.nameAfter text first
  let following := c.primitives.takeToken text last (.symbol ";")
  if following ≤ globals.position ∨ c.primitives.sameName text ⟨first, last⟩ h.item.bodyName ≠ true then none
  else some ⟨following, scanned.reads, scanned.writes, scanned.scan.assigned,
    (if h.item.kind = .procedure then some scanned.completedEffects else none), scanned.directCallees⟩

def installOutputs (c : OrdinaryCalls) (text : Source) (h : PackageHeader) (catalog : Visibility.Catalog)
    (start : InitializationFrame) : Option InitializationFrame := do
  if h.item.count = 0 then some start else
    let indices := formalIndices h.item
    let initialized ← indices.foldlM (fun state i => outputState c text catalog (h.signature.info.parameterAt i) state) start
    let frame ← appendOutputs c.primitives text h.signature.info indices initialized.frame
    some {initialized with frame}

def begun (c : OrdinaryCalls) (text : Source) (state : InitializationFrame) : InitializationFrame :=
  {state with frame := {state.frame with position := c.primitives.takeToken text state.frame.position (.word "begin")}}

def bodyScan (c : OrdinaryCalls) (text : Source) (h : PackageHeader) (catalog : Visibility.Catalog)
    (state : InitializationFrame) : ApplicationScan :=
  c.tail text (completionContextOf c.primitives state (decide (h.item.kind = .procedure))) (completionInput c.primitives h.item state)
    (if h.item.kind = .function then .returnOnly else .endOnly)
    (decide (h.item.kind = .procedure) && !state.initialized) catalog {}

inductive OrdinaryTree
  | locals (next : OrdinaryTree)
  | beginBody (next : OrdinaryTree)
  | outputs (next : OrdinaryTree)
  | valid (next : OrdinaryTree)
  | statements

def OrdinaryTree.eval (c : OrdinaryCalls) (text : Source) (globals : ParserState) (h : PackageHeader)
    (catalog : Visibility.Catalog) (state : InitializationFrame) : OrdinaryTree → Option ArmResult
  | .locals next => (enteredLocals c text h catalog state).bind (fun s => next.eval c text globals h catalog s)
  | .beginBody next => next.eval c text globals h catalog (begun c text state)
  | .outputs next => (installOutputs c text h catalog state).bind (fun s => next.eval c text globals h catalog s)
  | .valid next => if c.primitives.validState text state.frame then next.eval c text globals h catalog state else none
  | .statements => do
      let context := completionContextOf c.primitives state (decide (h.item.kind = .procedure))
      let scanned := bodyScan c text h catalog state
      let returned ← checkedReturn c text catalog h context scanned
      checkedEnding c text globals h returned

def ordinaryTree : OrdinaryTree := .locals (.beginBody (.outputs (.valid .statements)))

def ordinaryBody (c : OrdinaryCalls) : RunOrdinary := fun text globals h catalog =>
  ordinaryTree.eval c text globals h catalog {frame := h.frame}

theorem ordinary_function_read_only {c : OrdinaryCalls} {text catalog context scanned returned} {h : PackageHeader}
    (kind : h.item.kind = .function) (read : checkedReturn c text catalog h context scanned = some returned) :
    returned.writes = PackageBindings.emptyStateSet := by
  simp only [checkedReturn, kind, ↓reduceIte] at read
  split at read
  · contradiction
  · split at read
    · contradiction
    · rename_i good
      cases read
      exact Classical.not_not.mp fun writes => good (.inr writes)

theorem checkedEnding_source {c : OrdinaryCalls} {text globals h scanned arm}
    (accepted : checkedEnding c text globals h scanned = some arm) :
    let first := c.primitives.skipAt text (c.primitives.takeToken text scanned.scan.position (.word "end"))
    let last := c.primitives.nameAfter text first
    let following := c.primitives.takeToken text last (.symbol ";")
    globals.position < following ∧ c.primitives.sameName text ⟨first, last⟩ h.item.bodyName = true ∧
      arm = ⟨following, scanned.reads, scanned.writes, scanned.scan.assigned,
        (if h.item.kind = .procedure then some scanned.completedEffects else none), scanned.directCallees⟩ := by
  dsimp only [checkedEnding] at accepted
  split at accepted
  · contradiction
  · rename_i allowed
    cases accepted
    refine ⟨Nat.lt_of_not_ge (fun bad => allowed (.inl bad)), ?_, rfl⟩
    exact Classical.not_not.mp fun bad => allowed (.inr bad)

theorem checkedReturn_procedure {c : OrdinaryCalls} {text catalog ctx scanned returned} {h : PackageHeader}
    (kind : h.item.kind = .procedure) (read : checkedReturn c text catalog h ctx scanned = some returned) :
    returned = scanned := by
  simp only [checkedReturn, kind, reduceCtorEq, ↓reduceIte] at read
  split at read
  · contradiction
  · exact (Option.some.inj read).symm

theorem checkedEnding_procedure {c : OrdinaryCalls} {text globals scanned arm} {h : PackageHeader}
    (kind : h.item.kind = .procedure) (ending : checkedEnding c text globals h scanned = some arm) :
    arm.runtimeEffects = some scanned.completedEffects := by
  obtain ⟨_, _, recorded⟩ := checkedEnding_source ending
  rw [recorded]
  simp only [kind, ↓reduceIte]

/-- For an ordinary procedure the native footer stores the complete reached
effect record and adds precisely its direct runtime uses to the package. -/
theorem installed_procedure_effects {c : OrdinaryCalls} {text globals scanned arm} {h : PackageHeader}
    (kind : h.item.kind = .procedure) (ending : checkedEnding c text globals h scanned = some arm)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := arm.install h globals
    (out.info.routineAt out.info.completed).effectSummary = scanned.completedEffects ∧
      out.info.directUses = h.signature.info.directUses.union scanned.completedEffects.directUses := by
  have stored := checkedEnding_procedure kind ending
  dsimp only
  constructor
  · rw [arm.installed_routine h globals room]
    change arm.runtimeEffects.getD h.item.effectSummary = _
    exact congrArg (fun value => value.getD h.item.effectSummary) stored
  · change (match arm.runtimeEffects with
      | none => h.signature.info.directUses
      | some effects => h.signature.info.directUses.union effects.directUses) = _
    rw [stored]

/-- The runtime bits used for a package procedure invocation are exactly
those assigned from the full scan by the native completion footer. -/
theorem installed_procedure_summary {c : OrdinaryCalls} {text globals scanned arm} {h : PackageHeader}
    (kind : h.item.kind = .procedure) (ending : checkedEnding c text globals h scanned = some arm)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := arm.install h globals
    ProcedureEffects.Summary.ofExit scanned.scan.outputOnInvalid scanned.scan.facts.path =
      ProcedureEffects.ofMetadata (out.info.routineAt out.info.completed).effectSummary := by
  dsimp only
  exact (congrArg ProcedureEffects.ofMetadata (installed_procedure_effects kind ending room).1).symm

/-- Success exposes all the source-ordered states. The terminal statement and
the function's optional return use the same catalogue and the post-prefix frame. -/
theorem ordinary_source {c : OrdinaryCalls} {text globals h catalog arm}
    (accepted : ordinaryBody c text globals h catalog = some arm) :
    ∃ locals ready returned,
      enteredLocals c text h catalog {frame := h.frame} = some locals ∧
      installOutputs c text h catalog (begun c text locals) = some ready ∧
      c.primitives.validState text ready.frame = true ∧
      checkedReturn c text catalog h (completionContextOf c.primitives ready (decide (h.item.kind = .procedure))) (bodyScan c text h catalog ready) = some returned ∧
      checkedEnding c text globals h returned = some arm := by
  unfold ordinaryBody ordinaryTree at accepted
  simp only [OrdinaryTree.eval] at accepted
  obtain ⟨locals, localRead, next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨ready, initialized, checked⟩ := Option.bind_eq_some_iff.mp next
  split at checked
  · rename_i valid
    obtain ⟨result, read, ending⟩ := Option.bind_eq_some_iff.mp checked
    exact ⟨locals, ready, result, localRead, initialized, valid, read, ending⟩
  · contradiction

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
