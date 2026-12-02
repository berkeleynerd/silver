module

public import Silver.ScalarInitializerHeaderPayloadBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence Occurrence.Mixed

/-- The original parser state immediately before this object's declaration,
and the cursor returned by the declaration reader. -/
structure HeaderSite where
  parser : ParserState
  following : Nat
  row : Declaration

/-- This ordered inventory fixes the parser names for each initializer and
the checked facts installed before the next site. It has no runtime input. -/
inductive HeaderInventory (file : OriginalFile) (ctx : EntryContext) : Facts → List HeaderSite → Facts → Prop
  | done (facts) : HeaderInventory file ctx facts [] facts
  | step {facts site a rest final} :
      site.row.site = file.site ⟨site.parser.position, site.following⟩ →
      StoredTextPrefix site.parser facts → site.row.target.HeaderSites file.prefixBytes site.parser site.row.rhs →
      Mixed.EntriesAt (Mixed.HeaderEntry file.prefixBytes site.parser.names) site.row.scope.entries →
      site.row.Form ctx facts → site.row.admit ctx facts = some a →
      HeaderInventory file ctx (site.row.next ctx facts a) rest final →
      HeaderInventory file ctx facts (site :: rest) final

/-- Bounds of the text initializer itself or of the Boolean comparisons in
each original scalar or aggregate operand. Calls use the row's evaluator. -/
def Target.HeaderBounds (names : Bindings.BindingEnvironment) (store : TextStore) (eval : Evaluator)
    (state : State) : (t : Target) → t.Operand → t.Concrete → Prop
  | .text .., term, value => term.SiteBounds names store eval state value.bytes
  | .boolean .., term, _ => term.HeaderBounds names store eval state
  | .booleanArray _, terms, _ => ∀ t : BooleanOperand, List.Mem t terms → t.HeaderBounds names store eval state
  | _, _, _ => True

private theorem targetBounds {file : OriginalFile} {parser : ParserState} {facts : Facts} {ctx : EntryContext}
    {scope : Scope} {args : Inputs} {stores : Stores}
    (entry : args.Fits ctx) (fit : facts.Fits args stores) (prefixRows : StoredTextPrefix parser facts)
    (origins : facts.texts.DynamicBounds args.input stores.texts) (ready : scope.Ready ctx (scope.caller ctx facts))
    (target : Target) (rhs : target.Operand) (a : target.Abstract) (value : target.Concrete)
    (sites : target.HeaderSites file.prefixBytes parser rhs) (readable : target.readable (scope.caller ctx facts) rhs)
    (checked : target.check facts (scope.caller ctx facts) (scope.checker ctx (scope.caller ctx facts)) (scope.flow ctx facts) rhs = some a)
    (read : target.evaluate stores (scope.evaluator args.globals) (scope.state args stores) rhs = some value) :
    target.HeaderBounds parser.names stores.texts (scope.evaluator args.globals) (scope.state args stores) rhs value := by
  have frame : HeaderTextFrame parser.names stores.texts (scope.state args stores) :=
    ⟨prefixRows.count, prefixRows.metadata, prefixRows.names ▸ fit.texts, prefixRows.names ▸ origins, fun _ => rfl⟩
  have nested := Scope.agrees ready entry
  have allowed := scope.allowed entry fit
  cases target with
  | integer | integerArray | metadata => trivial
  | boolean i m =>
    obtain ⟨_, check, _⟩ := Option.map_eq_some_iff.mp checked
    exact BooleanOperand.headerBounds frame nested allowed entry.printable entry.capacity rhs sites readable check
  | booleanArray item =>
    change (if _ then _ else _) = some a at checked
    split at checked
    · rename_i all
      intro term present
      obtain ⟨branches, check⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all term present)
      exact BooleanOperand.headerBounds frame nested allowed entry.printable entry.capacity term
        (sites term present) (readable term present) check
    · contradiction
  | text i cell =>
    obtain ⟨estimate, check, accepted⟩ := Option.bind_eq_some_iff.mp checked
    split at accepted
    · rename_i domain
      rw [prefixRows.names] at check
      exact frame.initializer nested allowed entry.printable entry.capacity rhs check domain read (sites _ entry.capacity)
    · contradiction

/-- Evaluate each row before installing its result. The actual bounds store
for the following site is the store produced by this exact write. -/
inductive HeaderBoundsTrace (ctx : EntryContext) (args : Inputs) : Facts → Stores → List HeaderSite → Stores → Prop
  | done (facts stores) : HeaderBoundsTrace ctx args facts stores [] stores
  | step {facts stores site rest after} {a : site.row.target.Abstract} {v : site.row.target.Concrete} :
      site.row.admit ctx facts = some a →
      site.row.read args stores = some v → site.row.target.conforms args.input v = true →
      site.row.target.HeaderBounds site.parser.names stores.texts (site.row.scope.evaluator args.globals)
        (site.row.scope.state args stores) site.row.rhs v →
      site.row.scope.PayloadBounds ctx facts args stores site.parser.names →
      HeaderBoundsTrace ctx args (site.row.next ctx facts a) (site.row.target.installStores stores v) rest after →
      HeaderBoundsTrace ctx args facts stores (site :: rest) after

theorem HeaderBoundsTrace.executed {ctx args facts before sites after}
    (trace : HeaderBoundsTrace ctx args facts before sites after) :
    executeDeclarations args before (sites.map HeaderSite.row) = some after := by
  induction trace with
  | done => rfl
  | step _ read conforms _ _ _ ih =>
    simp only [List.map_cons, executeDeclarations, read, Option.bind_some, conforms, ↓reduceIte]
    exact ih

theorem HeaderInventory.execute {file ctx initial sites final} (inventory : HeaderInventory file ctx initial sites final)
    {args before} (entry : args.Fits ctx) (fit : initial.Fits args before)
    (origins : initial.texts.DynamicBounds args.input before.texts) :
    ∃ after, HeaderBoundsTrace ctx args initial before sites after ∧ final.Fits args after ∧ final.texts.DynamicBounds args.input after.texts := by
  induction inventory generalizing before with
  | done => exact ⟨before, .done _ _, fit, origins⟩
  | @step facts site a rest final loc prefixRows source payloads form admitted tail ih =>
    obtain ⟨value, read, matched, nextFit, _, trace⟩ := Declaration.execute entry fit form admitted
    have bound := targetBounds (file := file) entry fit prefixRows origins form.ready site.row.target site.row.rhs a value
      source form.readable admitted read
    have calls := Scope.payloadBounds entry fit prefixRows origins form.ready payloads
    have nextOrigins := trace.dynamicBounds entry ⟨form, by simp, fun _ _ => trivial⟩ fit origins
    obtain ⟨after, more, done, geometry⟩ := ih nextFit nextOrigins
    exact ⟨after, .step admitted read (site.row.target.conforms_of_match _ _ _ matched) bound calls more, done, geometry⟩

end Silver.ScalarFunctions.Initializers
