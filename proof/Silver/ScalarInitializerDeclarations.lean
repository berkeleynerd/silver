module

public import Silver.ScalarInitializerText
public import Silver.ScalarInitializerAggregates
public import Silver.ScalarCallExpressionActuals
public import Silver.ScalarCallSelectedBodies

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer ArrayBindings.InitializerCells

/-- Runtime inputs are shared by all the declaration steps in one invocation.
The package frame is read-only. Only the local stores below can change. -/
structure Inputs where
  input : Source
  valid : Bool
  globals : Frame

structure EntryContext where
  schema : StateSchema
  globals : Integer.Analysis
  globalRanges : Ranges
  globalBooleans : Boolean.Analysis
  path : PathFacts.Context
  hasArguments : Bool

structure Inputs.Fits (args : Inputs) (ctx : EntryContext) : Prop where
  globals : ctx.schema.Fits args.globals
  ranges : Integer.Fits ctx.globalRanges args.globals.integers
  path : ∃ rejected, ctx.path.Allows args.valid args.input.length rejected
  printable : Bindings.Printable args.input
  capacity : args.input.length ≤ maxSourceLength

structure Facts where
  captured : Ranges
  body : Ranges
  scalars : Integer.Analysis
  booleans : Boolean.Analysis
  texts : TextNames
  cells : Storage
  used : Nat
  integerArrays : ArrayBindings.Metadata

structure Stores where
  frame : Frame
  texts : TextStore

structure Facts.Fits (facts : Facts) (args : Inputs) (stores : Stores) : Prop where
  captured : Integer.Fits facts.captured stores.frame.integers
  body : Integer.Fits facts.body stores.frame.integers
  declared : Integer.Fits facts.scalars.declared stores.frame.integers
  texts : facts.texts.Fits args.input stores.texts
  arrays : ∀ old ∈ facts.integerArrays, NamedFits facts.cells old stores.frame.integers
  allocated : ∀ old ∈ facts.integerArrays, old.offset + old.descriptor.length ≤ facts.used

structure Scope where
  layout : FrameLayout
  catalog : Visibility.Catalog
  earlier : Frame → Bodies
  entries : List (Occurrence.Entry ExpressionActual)

/-- A callable prefix has the same declarations for every reached package
frame. Its previously checked bodies execute on every admitted input in
each fitting frame. Source-order construction supplies these laws. -/
structure EarlierBodiesReady (schema : StateSchema) (earlier : Frame → Bodies) : Prop where
  declarations : ∀ f g, SameDeclarations (earlier f) (earlier g)
  sound : ∀ {frame}, schema.Fits frame → ∀ {id body}, earlier frame id = some body →
    ∀ allowed, body.Sound allowed

theorem selectedBodies_ready (catalog : Visibility.Catalog) {definitions : List Definition}
    {packages : List SummaryRoutineEntry} {schema : StateSchema} (locals : DefinitionsChecked [] definitions)
    (safe : SummaryRoutinesSafeFrom schema .empty packages) :
    EarlierBodiesReady schema (selectedBodies catalog definitions packages) :=
  ⟨selectedBodies_declarations catalog definitions packages,
    fun fit _ _ selected allowed => selectedBodies_sound locals safe fit selected allowed⟩

def viewField (addresses : Nat → Address) (global localValues : Nat → α) : Nat → α := fun i =>
  match addresses i with | .global k => global k | .local k => localValues k

def Scope.caller (scope : Scope) (ctx : EntryContext) (facts : Facts) : Caller :=
  let ints := scope.layout.integers
  let bools := scope.layout.booleans
  ⟨ctx.hasArguments, facts.texts.shape,
    ⟨viewField ints ctx.globals.declared facts.scalars.declared, viewField ints ctx.globals.mutable facts.scalars.mutable,
     viewField ints ctx.globals.static facts.scalars.static, viewField ints ctx.globals.refinable facts.scalars.refinable⟩,
    ⟨viewField bools ctx.globalBooleans.initialized facts.booleans.initialized,
     viewField bools ctx.globalBooleans.mutable facts.booleans.mutable⟩, fun _ => True, ctx.hasArguments⟩

def Scope.flow (scope : Scope) (ctx : EntryContext) (facts : Facts) : Predicate.Flow :=
  ⟨ctx.path, (SharedRanges.mk ctx.globalRanges facts.captured).view scope.layout⟩

def Scope.state (scope : Scope) (args : Inputs) (stores : Stores) : State :=
  let visible := (SharedState.mk args.globals stores.frame).view scope.layout
  ⟨fun i => (stores.texts i).bytes, args.input, args.valid, visible.integers, visible.booleans⟩

theorem Scope.allowed (scope : Scope) {ctx facts args stores} (entry : Inputs.Fits args ctx)
    (fitting : Facts.Fits facts args stores) :
    (scope.caller ctx facts).Allows (scope.flow ctx facts) (scope.state args stores) := by
  obtain ⟨rejected, path⟩ := entry.path
  exact ⟨trivial, fitting.texts.shape, rejected, path,
    @SharedRanges.view_fits ⟨ctx.globalRanges, facts.captured⟩ ⟨args.globals, stores.frame⟩
      ⟨entry.ranges, fitting.captured⟩ scope.layout⟩

def Scope.checker (s : Scope) (ctx : EntryContext) (caller : Caller) : Checker :=
  checkAt (expressionActualOps caller) s.entries (s.earlier (initialState ctx.schema))

/-- Evaluation consults the written operands and executable bodies. Only the
static check uses the caller's abstract facts. -/
def evaluationCaller : Caller := ⟨false, Bindings.emptyShape, .empty, {}, fun _ => True, false⟩

def Scope.evaluator (s : Scope) (globals : Frame) : Evaluator :=
  evaluateAt (expressionActualOps evaluationCaller) s.entries (s.earlier globals)

private theorem evaluate_caller (a b : Caller) (entries : List (Occurrence.Entry ExpressionActual))
    (bodies : Bodies) (fuel : Nat) :
    Occurrence.evaluate (expressionActualOps a) entries bodies fuel = Occurrence.evaluate (expressionActualOps b) entries bodies fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext state key
    simp only [Occurrence.evaluate]
    rw [ih]
    rfl

theorem Scope.evaluator_with_caller (s : Scope) (frame : Frame) (caller : Caller) :
    s.evaluator frame = evaluateAt (expressionActualOps caller) s.entries (s.earlier frame) := by
  funext state key
  exact congrFun (congrFun (evaluate_caller _ _ _ _ (key.site.width + 1)) state) key

structure Scope.Ready (s : Scope) (ctx : EntryContext) (caller : Caller) : Prop where
  earlier : EarlierBodiesReady ctx.schema s.earlier
  actuals : ∀ e ∈ s.entries, ∀ a ∈ e.written, a.2.value.Readable caller

theorem Scope.agrees {s : Scope} {ctx : EntryContext} {caller : Caller} {args : Inputs}
    (ready : s.Ready ctx caller) (entry : args.Fits ctx) :
    Agrees caller.Allows (s.checker ctx caller) (s.evaluator args.globals) := by
  rw [Scope.evaluator_with_caller s _ caller]
  unfold checker
  rw [checkAt_declarations _ _ (ready.earlier.declarations (initialState ctx.schema) args.globals)]
  exact checked_execution (expressionActualOps_sound caller) ready.actuals
    (fun _ _ selected _ => ready.earlier.sound entry.globals selected _)

inductive Target
  | integer (index : Nat) (mutable : Bool) (declared : Interval)
  | boolean (index : Nat) (mutable : Bool)
  | integerArray (item : ArrayBindings.Binding)
  | booleanArray (item : ArrayBindings.Binding)
  | text (index : Nat) (cell : TextCell)
  | metadata

def Target.Operand : Target → Type
  | .integer .. => IntegerOperand
  | .boolean .. => BooleanOperand
  | .integerArray _ => List IntegerOperand
  | .booleanArray _ => List BooleanOperand
  | .text .. => TextTerm
  | .metadata => Unit

def Target.Abstract : Target → Type
  | .integer .. => Interval
  | .integerArray _ => List Interval
  | _ => Unit

def Target.Concrete : Target → Type
  | .integer .. => Int
  | .boolean .. => Bool
  | .integerArray _ => List Int
  | .booleanArray _ => List Bool
  | .text .. => TextValue
  | .metadata => Unit

def Target.readable (caller : Caller) : (t : Target) → t.Operand → Prop
  | .boolean .., rhs => rhs.Readable caller
  | .booleanArray _, terms => ∀ t : BooleanOperand, List.Mem t terms → t.Readable caller
  | _, _ => True

def Target.check (facts : Facts) (caller : Caller) (checker : Checker) (flow : Predicate.Flow) :
    (t : Target) → t.Operand → Option t.Abstract
  | .integer _ _ domain, rhs => captureInteger checker flow domain rhs
  | .boolean .., rhs => (rhs.analyze caller checker flow).map fun _ => ()
  | .integerArray item, terms => terms.mapM (captureInteger checker flow item.componentBounds)
  | .booleanArray _, terms =>
      if terms.all (fun rhs => (rhs.analyze caller checker flow).isSome) then some () else none
  | .text _ cell, rhs => do
      let estimate ← rhs.check facts.texts caller checker flow
      if estimate.accepts cell.domain then some () else none
  | .metadata, _ => some ()

def Target.evaluate (stores : Stores) (evaluator : Evaluator) (state : State) :
    (t : Target) → t.Operand → Option t.Concrete
  | .integer .., rhs => rhs.evaluate evaluator state
  | .boolean .., rhs => rhs.evaluate evaluator state
  | .integerArray _, terms => terms.mapM (IntegerOperand.evaluate evaluator state)
  | .booleanArray _, terms => terms.mapM (BooleanOperand.evaluate evaluator state)
  | .text .., rhs => rhs.evaluate stores.texts evaluator state
  | .metadata, _ => some ()

def Target.Matches (input : Source) : (t : Target) → t.Abstract → t.Concrete → Prop
  | .integer _ _ declared, b, v => WithinComponent b declared ∧ b.Contains v
  | .integerArray item, pairs, values => pairs.length = item.descriptor.length ∧ SegmentFits item.componentBounds pairs values
  | .booleanArray item, _, values => values.length = item.length
  | .text _ cell, _, value => value.Fits input cell.domain
  | _, _, _ => True

/-- Main uses native slot indices. A package routine uses the first original
name byte as a persistent address across compacted frames. Both allocations
must preserve every existing physical array cell. -/
def Facts.FreshInteger (facts : Facts) (i : Nat) : Prop :=
  facts.captured i = none ∧ ∀ old ∈ facts.integerArrays, ¬old.descriptor.ContainsCell i

theorem Facts.freshInteger_slot {facts : Facts} {i : Nat} (slot : i ≤ ArrayBindings.scalarLimit)
    (fresh : facts.captured i = none) : facts.FreshInteger i := by
  refine ⟨fresh, ?_⟩
  intro old _ inside
  have lower := inside.1
  change ArrayBindings.scalarLimit + 1 + old.offset ≤ i at lower
  omega

theorem Facts.freshInteger_package {facts : Facts} {i : Nat} (empty : facts.integerArrays = [])
    (fresh : facts.captured i = none) : facts.FreshInteger i :=
  ⟨fresh, fun _ member => by rw [empty] at member; cases member⟩

/-- These are allocation and kind facts about the new source binding. The
runtime theorem is independent of the spellings and the previous values. -/
def Target.Placed (facts : Facts) : (t : Target) → t.Operand → Prop
  | .integer i _ _, _ => facts.FreshInteger i
  | .boolean i _, _ => facts.booleans.initialized i = false
  | .integerArray item, terms =>
      item.isBoolean = false ∧ item.viewSlot = 0 ∧ item.offset = facts.used ∧
      terms.length = item.length ∧ item.length = item.descriptor.length ∧ item.offset + item.length ≤ ArrayBindings.maxElements
  | .booleanArray item, terms =>
      item.isBoolean = true ∧ item.viewSlot = 0 ∧ item.offset = facts.used ∧
      terms.length = item.length ∧ item.length = item.booleanDescriptor.length ∧ item.offset + item.length ≤ ArrayBindings.maxElements
  | .text i _, _ => facts.texts i = none
  | .metadata, _ => True

private theorem mapM_length {f : α → Option β} {xs : List α} {ys : List β}
    (found : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases found; rfl
  | cons x rest ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨_, _, tail, remaining, rfl⟩ := found
    simp only [List.length_cons, ih remaining]

theorem Target.sound {args : Inputs} {ctx : EntryContext} {facts : Facts} {stores : Stores}
    (s : Scope) (fitting : facts.Fits args stores) (entry : args.Fits ctx)
    (ready : s.Ready ctx (s.caller ctx facts)) (t : Target) (rhs : t.Operand) (a : t.Abstract)
    (placed : t.Placed facts rhs) (readable : t.readable (s.caller ctx facts) rhs)
    (checked : t.check facts (s.caller ctx facts) (s.checker ctx (s.caller ctx facts)) (s.flow ctx facts) rhs = some a) :
    ∃ v, t.evaluate stores (s.evaluator args.globals) (s.state args stores) rhs = some v ∧ t.Matches args.input a v := by
  have allowed := s.allowed entry fitting
  have calls := Scope.agrees ready entry
  cases t with
  | integer i m d =>
    obtain ⟨within, v, result, fit⟩ := captureInteger_sound calls allowed checked
    exact ⟨v, result, within, fit⟩
  | boolean i m =>
    obtain ⟨_, analyzed, _⟩ := Option.map_eq_some_iff.mp checked
    obtain ⟨v, result, _⟩ := rhs.sound calls readable allowed analyzed
    exact ⟨v, result, trivial⟩
  | integerArray item =>
    obtain ⟨values, run, segment⟩ := integer_aggregate_sound calls allowed _ _ checked
    exact ⟨values, run, (mapM_length checked).trans (placed.2.2.2.1.trans placed.2.2.2.2.1), segment⟩
  | booleanArray item =>
    simp only [Target.check] at checked
    split at checked
    · rename_i all
      obtain ⟨v, result, length⟩ := boolean_aggregate_sound calls allowed rhs readable all
      exact ⟨v, result, length.trans placed.2.2.2.1⟩
    · contradiction
  | text i cell =>
    obtain ⟨estimate, checkedRhs, rest⟩ := Option.bind_eq_some_iff.mp checked
    split at rest
    · rename_i accepted
      obtain ⟨v, result, fit⟩ := rhs.sound calls allowed fitting.texts entry.printable entry.capacity checkedRhs
      exact ⟨v, result, estimate.accepts_sound accepted fit⟩
    · contradiction
  | metadata => exact ⟨(), rfl, trivial⟩

def Target.installFacts (before : Facts) (caller : Caller) : (t : Target) → t.Operand → t.Abstract → Facts
  | .integer i m d, rhs, b =>
    {before with
      captured := put before.captured i (some b)
      body := put before.body i (some (if m then d else b))
      scalars := ⟨put before.scalars.declared i (some d), put before.scalars.mutable i m,
        put before.scalars.static i (!m && rhs.isStatic caller.analysis.static),
        put before.scalars.refinable i (m || decide (b.lower < b.upper))⟩}
  | .boolean i m, _, _ => {before with booleans := before.booleans.initialize i m}
  | .integerArray item, _, pairs =>
    let domains := List.replicate pairs.length item.componentBounds
    {before with
      captured := installRanges before.captured item pairs
      body := installRanges before.body item domains
      scalars := {before.scalars with declared := installRanges before.scalars.declared item domains}
      cells := install before.cells item.offset pairs
      used := item.offset + item.length
      integerArrays := before.integerArrays ++ [item]}
  | .booleanArray item, _, _ =>
    {before with
      booleans := item.booleanDescriptor.initializeAnalysis before.booleans item.mutable
      cells := install before.cells item.offset (List.replicate item.length (.singleton 0))
      used := item.offset + item.length}
  | .text i cell, _, _ => {before with texts := Bindings.put before.texts i (some cell)}
  | .metadata, _, _ => before

def Target.installStores (before : Stores) : (t : Target) → t.Concrete → Stores
  | .integer i _ _, value => {before with frame := {before.frame with integers := put before.frame.integers i value}}
  | .boolean i _, value => {before with frame := {before.frame with booleans := Boolean.put before.frame.booleans i value}}
  | .integerArray item, values =>
    {before with frame := {before.frame with integers := item.descriptor.initializeValues before.frame.integers values}}
  | .booleanArray item, values =>
    {before with frame := {before.frame with booleans := item.booleanDescriptor.initializeValues before.frame.booleans values}}
  | .text i _, value => {before with texts := Bindings.put before.texts i value}
  | .metadata, _ => before

private theorem full_components {c : Interval} {pairs : List Interval} {values : List Int} (fit : SegmentFits c pairs values) :
    SegmentFits c (List.replicate pairs.length c) values := by
  refine ⟨by simpa using fit.length, ?_⟩
  intro i h
  have inside : i < pairs.length := by simpa using h
  obtain ⟨⟨ord, low, high⟩, v⟩ := fit.fits i inside
  simp only [List.getElem_replicate]
  exact ⟨⟨Int.le_trans low (Int.le_trans ord high), Int.le_refl _, Int.le_refl _⟩,
    Int.le_trans low v.1, Int.le_trans v.2 high⟩

theorem Target.install_fits {before : Facts} {args : Inputs} {stores : Stores} (fitting : before.Fits args stores)
    (caller : Caller) (t : Target) (rhs : t.Operand) (a : t.Abstract) (v : t.Concrete)
    (placed : t.Placed before rhs) (concrete : t.Matches args.input a v) :
    (t.installFacts before caller rhs a).Fits args (t.installStores stores v) := by
  cases t with
  | integer i m d =>
    obtain ⟨inBounds, val⟩ := concrete
    have domain : d.Contains v := ⟨Int.le_trans inBounds.2.1 val.1, Int.le_trans val.2 inBounds.2.2⟩
    refine ⟨put_fits fitting.captured val, put_fits fitting.body (by cases m <;> assumption),
      put_fits fitting.declared domain, fitting.texts, ?_, fitting.allocated⟩
    intro old mem offset within
    have same := fitting.arrays old mem offset within
    have distinct : old.descriptor.base + offset ≠ i := by
      rintro rfl
      exact placed.2 old mem ⟨Nat.le_add_right _ _, Nat.add_lt_add_left within _⟩
    have address := old.descriptor.address_offset offset
    change old.descriptor.address (old.bounds.lower + (offset : Int)) = _ at address
    simpa only [Target.installFacts, Target.installStores, ArrayDescriptor.project, address, put, distinct, ↓reduceIte] using same
  | boolean i m => exact ⟨fitting.captured, fitting.body, fitting.declared, fitting.texts, fitting.arrays, fitting.allocated⟩
  | integerArray item =>
    obtain ⟨_, _, start, count, width, _⟩ := placed
    obtain ⟨length, segment⟩ := concrete
    have old := fun (entry : ArrayBindings.Binding) (member : entry ∈ before.integerArrays) =>
      start.symm ▸ fitting.allocated entry member
    refine ⟨installRanges_fits fitting.captured item segment, installRanges_fits fitting.body item (full_components segment),
      installRanges_fits fitting.declared item (full_components segment), fitting.texts,
      install_named segment length fitting.arrays old, ?_⟩
    intro entry mem
    rcases List.mem_append.mp mem with member | last
    · exact Nat.le_trans (old entry member) (Nat.le_add_right ..)
    · cases List.mem_singleton.mp last; rw [← width]; exact Nat.le_refl _
  | booleanArray item =>
    obtain ⟨_, _, start, _, _, _⟩ := placed
    refine ⟨fitting.captured, fitting.body, fitting.declared, fitting.texts, ?_, ?_⟩
    · intro old mem i h
      have oldEnd := fitting.allocated old mem
      change _ ∧ _
      simp only [Target.installFacts, Target.installStores, install_outside _ _ _ (Or.inl (by omega :
        old.offset + 1 + i ≤ item.offset))]
      exact fitting.arrays old mem i h
    · intro old mem
      exact Nat.le_trans (fitting.allocated old mem) (start ▸ Nat.le_add_right ..)
  | text i cell =>
    change TextValue at v
    change v.Fits args.input cell.domain at concrete
    refine ⟨fitting.captured, fitting.body, fitting.declared, ?_, fitting.arrays, fitting.allocated⟩
    intro j c found
    by_cases same : j = i
    · subst j
      change Bindings.put before.texts i (some cell) i = some c at found
      rw [Bindings.put_same] at found
      cases found
      change (Bindings.put stores.texts i v i).Fits args.input cell.domain
      rwa [Bindings.put_same]
    · change Bindings.put before.texts i (some cell) j = some c at found
      rw [Bindings.put_other _ _ _ _ same] at found
      change (Bindings.put stores.texts i v j).Fits args.input c.domain
      rw [Bindings.put_other _ _ _ _ same]
      exact fitting.texts j c found
  | metadata => exact fitting

end Silver.ScalarFunctions.Initializers
