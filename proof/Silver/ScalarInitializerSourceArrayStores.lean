module

public import Silver.ScalarInitializerSourceArrays

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

private theorem mapM_components (cs : List (Component α)) (separate : Component α → Option β) (joined : α → Option β)
    (same : ∀ c ∈ cs, separate c = joined c.term) : cs.mapM separate = (cs.map Component.term).mapM joined := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, same c List.mem_cons_self,
      ih fun t h => same t (List.mem_cons_of_mem c h)]

def Component.integerValue (caller : Caller) (bodies : Bodies) (state : State) (c : Component IntegerOperand) : Option Int :=
  c.term.evaluate (evaluateAt (expressionActualOps caller) c.parsed.value.entries bodies) state

def Component.booleanValue (caller : Caller) (bodies : Bodies) (state : State) (c : Component BooleanOperand) : Option Bool :=
  c.term.evaluate (evaluateAt (expressionActualOps caller) c.parsed.value.entries bodies) state

/-- The runtime array row uses each component's own original call table, the
same incoming store and the reached callable bodies for that execution. -/
theorem AggregateValuesAt.integer_evaluation {file : OriginalFile} {g : Mixed.Grammar file.prefixBytes IntegerOperand}
    {check : Component IntegerOperand → Option β} {n p out} (source : AggregateValuesAt g check n p out)
    (s : Scope) (ctx : EntryContext) (before : Facts) (span : ApplicationUnits.Span) (item : ArrayBindings.Binding)
    (first : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (original : g.Original (s.caller ctx before) ExpressionActual.integer)
    (args : Inputs) (stores : Stores) :
    let cs := out.rows.map Prod.fst
    (originalIntegerArray file span s item cs).read args stores =
      cs.mapM (Component.integerValue (s.caller ctx before) (s.earlier args.globals) (s.state args stores)) := by
  let cs := out.rows.map Prod.fst
  have originals := source.originals first bound original
  have ordered := (source.extent bound).2.2.2
  change (cs.map Component.term).mapM (IntegerOperand.evaluate ((s.withEntries (componentEntries cs)).evaluator args.globals)
    (s.state args stores)) = _
  rw [Scope.evaluator_with_caller _ _ (s.caller ctx before)]
  symm
  apply mapM_components
  intro c member
  exact (integer_component_results originals ordered member (s.earlier (initialState ctx.schema)) (s.earlier args.globals)
    (s.flow ctx before) (s.state args stores)).2

theorem AggregateValuesAt.boolean_evaluation {file : OriginalFile} {g : Mixed.Grammar file.prefixBytes BooleanOperand}
    {check : Component BooleanOperand → Option β} {n p out} (source : AggregateValuesAt g check n p out)
    (s : Scope) (ctx : EntryContext) (before : Facts) (span : ApplicationUnits.Span) (item : ArrayBindings.Binding)
    (first : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (original : g.Original (s.caller ctx before) ExpressionActual.boolean)
    (args : Inputs) (stores : Stores) :
    let cs := out.rows.map Prod.fst
    (originalBooleanArray file span s item cs).read args stores =
      cs.mapM (Component.booleanValue (s.caller ctx before) (s.earlier args.globals) (s.state args stores)) := by
  let cs := out.rows.map Prod.fst
  have originals := source.originals first bound original
  have ordered := (source.extent bound).2.2.2
  change (cs.map Component.term).mapM (BooleanOperand.evaluate ((s.withEntries (componentEntries cs)).evaluator args.globals)
    (s.state args stores)) = _
  rw [Scope.evaluator_with_caller _ _ (s.caller ctx before)]
  symm
  apply mapM_components
  intro c member
  exact (boolean_component_results originals ordered member (s.earlier (initialState ctx.schema)) (s.earlier args.globals)
    (s.flow ctx before) (s.state args stores)).2

def ArrayReading.values (file : OriginalFile) (state : Compose.ParserState) (s : Scope) (ctx : EntryContext)
    (before : Facts) (args : Inputs) (stores : Stores) : (read : ArrayReading) → Option (read.row file state s).target.Concrete
  | .integers out => (out.rows.map Prod.fst).mapM (Component.integerValue (s.caller ctx before) (s.earlier args.globals) (s.state args stores))
  | .booleans out => (out.rows.map Prod.fst).mapM (Component.booleanValue (s.caller ctx before) (s.earlier args.globals) (s.state args stores))

theorem ArrayReading.Source.evaluation {file arguments state before ctx s integers booleans read}
    (source : ArrayReading.Source file arguments state before ctx s integers booleans read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (types : ArrayBindings.ValidTypes file.prefixBytes state.arrayNames.types) (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames)
    (io : (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) integers).Original
      (s.caller ctx before) ExpressionActual.integer)
    (bo : (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) booleans).Original
      (s.caller ctx before) ExpressionActual.boolean)
    (args : Inputs) (stores : Stores) :
    (read.row file state s).read args stores = read.values file state s ctx before args stores := by
  have start := source.cursor bound types subtypes
  have inFile := Nat.le_trans first (Nat.le_of_lt start.1)
  cases read with
  | integers out => exact source.2.1.integer_evaluation s ctx before _ _ inFile start.2 io args stores
  | booleans out => exact source.2.1.boolean_evaluation s ctx before _ _ inFile start.2 bo args stores

/-- Every written component is installed at its own Ada index in this run's
store. The physical Boolean cells reserve space independently of these bits. -/
def ArrayReading.Installed (file : OriginalFile) (state : Compose.ParserState) (s : Scope) (stores : Stores) :
    (read : ArrayReading) → (read.row file state s).target.Concrete → Prop
  | .integers _, values =>
    let item := (Compose.arrayDeclarationParts file.prefixBytes state).binding state
    let cells : List Int := values
    ∀ i, i < cells.length → item.descriptor.project stores.frame.integers (item.bounds.lower + (i : Int)) = cells[i]!
  | .booleans _, values =>
    let item := (Compose.arrayDeclarationParts file.prefixBytes state).binding state
    let cells : List Bool := values
    ∀ i, i < cells.length → item.booleanDescriptor.project stores.frame.booleans (item.bounds.lower + (i : Int)) = cells[i]!

theorem ArrayReading.installs (file : OriginalFile) (state : Compose.ParserState) (s : Scope) (before : Stores)
    (read : ArrayReading) (v : (read.row file state s).target.Concrete) :
    read.Installed file state s ((read.row file state s).target.installStores before v) v := by
  cases read with
  | integers => exact fun _ inside => ArrayDescriptor.initialize_at inside
  | booleans => exact fun _ inside => Boolean.ArrayDescriptor.initialize_read inside

theorem ArrayReading.Source.execute {file arguments state before ctx s integers booleans read}
    (source : ArrayReading.Source file arguments state before ctx s integers booleans read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (scalars : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (allocation : StoredArrayPrefix file.prefixBytes state before) (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames)
    (layout : s.layout = localLayout) (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (io : (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) integers).Original
      (s.caller ctx before) ExpressionActual.integer)
    (bo : (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) booleans).Original
      (s.caller ctx before) ExpressionActual.boolean)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) {args stores} (entry : Inputs.Fits args ctx) (fit : Facts.Fits before args stores) :
    let d := read.row file state s
    let a := read.captured file state s
    let final := d.next ctx before a
    ∃ v, read.values file state s ctx before args stores = some v ∧ d.target.Matches args.input a v ∧
      let out := d.target.installStores stores v
      executeDeclarations args stores [d] = some out ∧ read.Installed file state s out v ∧
        final.Fits args out ∧ Extends before stores final out ∧ Trace ctx args before stores [d] final out := by
  let d := read.row file state s
  obtain ⟨formed, admitted⟩ := source.row first bound scalars bits allocation subtypes layout path io bo earlier
  obtain ⟨v, evaluated, matched, fitAfter, extension, trace⟩ := Declaration.execute entry fit formed admitted
  have value := source.evaluation first bound allocation.environment.1.1 subtypes io bo args stores
  refine ⟨v, value.symm.trans evaluated, matched, ?_, read.installs _ _ _ _ _, fitAfter, extension, trace⟩
  change ((d.read args stores).bind fun v => if d.target.conforms args.input v then some (d.target.installStores stores v) else none) = some _
  rw [show d.read args stores = some v from evaluated, Option.bind_some]
  exact ite_eq_left (d.target.conforms_of_match _ _ _ matched)

end Silver.ScalarFunctions.Initializers
