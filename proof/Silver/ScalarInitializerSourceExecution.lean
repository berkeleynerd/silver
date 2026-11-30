module

public import Silver.ScalarInitializerSourceBoolean
public import Silver.ScalarInitializerSourceEntries

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

/-- A successful source row executes once against the preceding stores. The
same concrete value advances the trace and every affected store projection. -/
theorem Declaration.execute {d : Declaration} {ctx before args stores} {a : d.target.Abstract}
    (entry : Inputs.Fits args ctx) (fit : Facts.Fits before args stores)
    (form : d.Form ctx before) (checked : d.admit ctx before = some a) :
    ∃ value, d.read args stores = some value ∧ d.target.Matches args.input a value ∧
      let final := d.next ctx before a
      let out := d.target.installStores stores value
      final.Fits args out ∧ Extends before stores final out ∧ Trace ctx args before stores [d] final out := by
  obtain ⟨value, read, matched⟩ := d.target.sound d.scope fit entry form.ready d.rhs a form.placed form.readable checked
  have after := d.target.install_fits fit (d.scope.caller ctx before) d.rhs a value form.placed matched
  exact ⟨value, read, matched, after, d.target.extends before stores (d.scope.caller ctx before) d.rhs a value
    form.placed form.fresh matched, .step checked read matched after (.done _ _)⟩

theorem original_argument_entry {file : OriginalFile} {before after : Compose.ParserState} {fallback}
    (source : Compose.ArgumentAt file.prefixBytes before fallback after) {schema : StateSchema}
    (valid : schema.Valid) (globals : Integer.Analysis) (booleans : Boolean.Analysis) (raw : Arguments.Runtime.Arguments) :
    let ctx := mainContext schema globals booleans true
    let args := sourceMainInputs schema (some fallback) raw
    let row := argumentRow file before after
    let entry := freshStores emptyFrame
    let final := row.next ctx emptyFacts ()
    let out := row.target.installStores entry (.canonical args.input)
    executeDeclarations args entry [row] = some out ∧ final.Fits args out ∧
      final.texts = TextNames.ofBindings after.names ∧ out.texts 1 = .canonical args.input ∧
      Trace ctx args emptyFacts entry [row] final out := by
  let ctx := mainContext schema globals booleans true
  let args := sourceMainInputs schema (some fallback) raw
  let d := argumentRow file before after
  let entry := freshStores emptyFrame
  have noPrior : before.names = [] := by cases source with | argument _ _ _ names _ => exact names
  have tables : emptyFacts.texts = TextNames.ofBindings before.names := by
    rw [noPrior]; funext i
    simp [emptyFacts, initialFacts, TextNames.ofBindings, Bindings.BindingEnvironment.get]
  have row := argument_source_row (file := file) (ctx := ctx) rfl tables (readArgument_iff.mpr source)
  have entryFit := sourceMainInputs_fit valid globals booleans (some fallback) raw
  obtain ⟨value, read, matched, good, _, trace⟩ := Declaration.execute entryFit (emptyFacts_fits args) row.form row.admitted
  have actual := argument_row_execution row schema raw entry
  have same : value = .canonical args.input := Option.some.inj (read.symm.trans actual.1)
  subst value
  refine ⟨?_, good, row.projected, actual.2.1, trace⟩
  change ((d.read args entry).bind fun v => if d.target.conforms args.input v then
    some (d.target.installStores entry v) else none) = some _
  rw [show d.read args entry = some (show d.target.Concrete from TextValue.canonical args.input) from read,
    Option.bind_some]
  exact ite_eq_left (d.target.conforms_of_match _ _ _ matched)

theorem IntegerSourceAt.execute {file arguments state before ctx s integers read}
    (source : IntegerSourceAt file arguments state before ctx s integers read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (prefixRows : StoredScalarPrefix state before) (layout : s.layout = localLayout)
    (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (original : (read.head.grammar state integers).Original (s.caller ctx before) ExpressionActual.integer)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) {args stores} (entry : Inputs.Fits args ctx)
    (fit : Facts.Fits before args stores) :
    let d := read.row file state s
    let final := d.next ctx before read.value.bounds
    ∃ value : Int, read.value.evaluate (s.caller ctx before) (s.earlier args.globals) (s.state args stores) = some value ∧
      read.value.bounds.Contains value ∧
      let out := d.target.installStores stores value
      out.frame.integers (state.scalarNames.length + 1) = value ∧ final.Fits args out ∧
        Extends before stores final out ∧ Trace ctx args before stores [d] final out := by
  obtain ⟨_, _, form, admitted⟩ := source.row first bound prefixRows layout path original earlier
  obtain ⟨value, evaluated, matched, fitAfter, extension, trace⟩ := Declaration.execute entry fit form admitted
  have same := original_integer_evaluation file ⟨state.position, read.following⟩ s ctx before
    (state.scalarNames.length + 1) (decide (read.head.constantAfter = 0)) read.head.constraint.bounds read.value args stores
  refine ⟨value, same.symm.trans evaluated, matched.2, ?_, fitAfter, extension, trace⟩
  change put stores.frame.integers _ value _ = value
  exact ite_eq_left (rfl : state.scalarNames.length + 1 = state.scalarNames.length + 1)

theorem BooleanSourceAt.execute {file arguments state before ctx s conditions read}
    (source : BooleanSourceAt file arguments state before ctx s conditions read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (prefixRows : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (layout : s.layout = localLayout) (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (original : (booleanDeclarationGrammar state conditions).Original (s.caller ctx before) ExpressionActual.boolean)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) {args stores} (entry : Inputs.Fits args ctx)
    (fit : Facts.Fits before args stores) :
    let d := read.row file state s
    let final := d.next ctx before ()
    ∃ value : Bool, read.value.evaluate (s.caller ctx before) (s.earlier args.globals) (s.state args stores) = some value ∧
      let out := d.target.installStores stores value
      out.frame.booleans (state.booleanNames.length + 1) = value ∧ final.Fits args out ∧
        Extends before stores final out ∧ Trace ctx args before stores [d] final out := by
  obtain ⟨_, form, admitted⟩ := source.row first bound prefixRows bits layout path original earlier
  obtain ⟨value, evaluated, _, fitAfter, extension, trace⟩ := Declaration.execute entry fit form admitted
  have same := original_boolean_evaluation file ⟨state.position, read.following⟩ s ctx before
    (state.booleanNames.length + 1) (decide ((Compose.booleanDeclarationParts file.prefixBytes state).constantAfter = 0))
    read.value args stores
  refine ⟨value, same.symm.trans evaluated, ?_, fitAfter, extension, trace⟩
  change Boolean.put stores.frame.booleans _ value _ = value
  exact Boolean.put_same ..

end Silver.ScalarFunctions.Initializers
