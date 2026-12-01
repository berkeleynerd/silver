module

public import Silver.ScalarInitializerTextObligations
public import Silver.PredicateChecks

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Integer

def Target.initializerChecks (facts : Facts) (caller : Caller) (checker : Checker) (calls : CallObligations)
    (flow : Predicate.Flow) : (t : Target) → t.Operand → List Predicate.Obligation
  | .integer _ _ domain, term => (ExpressionActual.integer term).obligations caller checker calls flow (.integer domain)
  | .boolean .., term => term.obligations caller checker calls flow
  | .integerArray item, terms =>
      .scalar (.arrayLength terms.length item.length) :: terms.flatMap fun term =>
        (ExpressionActual.integer term).obligations caller checker calls flow (.integer item.componentBounds)
  | .booleanArray item, terms =>
      .scalar (.arrayLength terms.length item.length) :: terms.flatMap fun (term : BooleanOperand) =>
        term.obligations caller checker calls flow
  | .text _ cell, term =>
      term.initializerChecks facts.texts caller checker calls flow ++ match term.check facts.texts caller checker flow with
      | some estimate => estimate.targetChecks flow cell.domain
      | none => [.impossible]
  | .metadata, _ => []

private theorem integerArrayChecks {caller : Caller} {checker calls flow domain}
    (complete : CallObligations.Complete calls checker) (terms : List IntegerOperand) {pairs}
    (accepted : terms.mapM (captureInteger checker flow domain) = some pairs) :
    Predicate.discharged (terms.flatMap fun term =>
      (ExpressionActual.integer term).obligations caller checker calls flow (.integer domain)) = true := by
  induction terms generalizing pairs with
  | nil => rfl
  | cons term rest ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at accepted
    obtain ⟨b, captured, bs, more, _⟩ := accepted
    have head := expressionActualObligations_complete caller checker calls complete flow (.integer domain)
      (.integer term) (captureInteger_actual (caller := caller) captured)
    simp only [List.flatMap_cons, Predicate.discharged_append, head, ih more, Bool.true_and]

private theorem booleanArrayChecks {caller : Caller} {checker calls flow}
    (complete : CallObligations.Complete calls checker) (terms : List BooleanOperand)
    (accepted : terms.all (fun term => (term.analyze caller checker flow).isSome) = true) :
    Predicate.discharged (terms.flatMap fun term => term.obligations caller checker calls flow) = true := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    obtain ⟨head, more⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨_, analyzed⟩ := Option.isSome_iff_exists.mp head
    simp only [List.flatMap_cons, Predicate.discharged_append, term.obligations_discharge complete analyzed,
      ih more, Bool.true_and]

theorem Target.initializerChecks_discharge {caller : Caller} {facts checker calls flow}
    (complete : CallObligations.Complete calls checker) (target : Target) (rhs : target.Operand) {a : target.Abstract}
    (placed : target.Placed facts rhs) (accepted : target.check facts caller checker flow rhs = some a) :
    Predicate.discharged (target.initializerChecks facts caller checker calls flow rhs) = true := by
  cases target with
  | integer _ _ domain =>
    exact expressionActualObligations_complete caller checker calls complete flow (.integer domain)
      (.integer rhs) (captureInteger_actual (caller := caller) accepted)
  | boolean =>
    obtain ⟨_, analyzed, _⟩ := Option.map_eq_some_iff.mp accepted
    exact rhs.obligations_discharge complete analyzed
  | integerArray item =>
    have rhsChecks := integerArrayChecks (caller := caller) complete rhs accepted
    change (decide (rhs.length = item.length) && _) = true
    rw [decide_eq_true placed.2.2.2.1, Bool.true_and]
    exact rhsChecks
  | booleanArray item =>
    change (if _ then some () else none) = some a at accepted
    split at accepted
    · rename_i good
      change (decide (rhs.length = item.length) && _) = true
      rw [decide_eq_true placed.2.2.2.1, Bool.true_and]
      exact booleanArrayChecks complete rhs good
    · contradiction
  | text _ cell =>
    obtain ⟨estimate, found, good⟩ := Option.bind_eq_some_iff.mp accepted
    split at good
    · rename_i fit
      simp only [initializerChecks, found, Predicate.discharged_append, rhs.initializerChecks_discharge complete found,
        estimate.targetChecks_discharge fit, Bool.true_and]
    · contradiction
  | metadata => rfl

def Declaration.initializerChecks (ctx : EntryContext) (before : Facts) (d : Declaration) : List Predicate.Obligation :=
  let caller := d.scope.caller ctx before
  let bodies := d.scope.earlier (Packages.initialState ctx.schema)
  d.target.initializerChecks before caller (d.scope.checker ctx caller)
    (expressionCallObligations caller d.scope.entries bodies) (d.scope.flow ctx before) d.rhs

theorem Declaration.initializerChecks_discharge {ctx before d} {a : d.target.Abstract} (form : Declaration.Form d ctx before)
    (accepted : d.admit ctx before = some a) : Predicate.discharged (d.initializerChecks ctx before) = true :=
  d.target.initializerChecks_discharge (expressionCallObligations_complete _ _ _) d.rhs form.placed accepted

/-- Each declaration contributes its original RHS schemas at its own incoming
store. A failed intermediate admission cannot silently erase the suffix. -/
def initializerChecks (ctx : EntryContext) : Facts → List Declaration → List Predicate.Obligation
  | _, [] => []
  | before, d :: rest => d.initializerChecks ctx before ++ match d.admit ctx before with
    | none => [.impossible]
    | some a => initializerChecks ctx (d.next ctx before a) rest

theorem initializerChecks_discharge {ctx before items final} (formed : Formed ctx before items)
    (checked : checkDeclarations ctx before items = some final) :
    Predicate.discharged (initializerChecks ctx before items) = true := by
  induction items generalizing before with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨a, head, more⟩ := Option.bind_eq_some_iff.mp checked
    simp only [initializerChecks, head, Predicate.discharged_append, d.initializerChecks_discharge formed.1 head,
      ih (formed.2.2 _ head) more, Bool.true_and]

theorem StoredObjectsAt.checks_fragment {region file arguments ctx s readers state facts result}
    (source : StoredObjectsAt region file arguments ctx s readers state facts result)
    (layout : s.layout = localLayout) (earlier : EarlierBodiesReady ctx.schema s.earlier)
    (original : ∀ {state before r}, StoredPrefix file ctx state before →
      StoredObject.ReadBy file arguments state before ctx s (readers state before) r →
      r.Original file state (s.caller ctx before) (readers state before))
    (first : file.first ≤ state.position) (bounded : state.position ≤ file.prefixBytes.length + 1)
    (start : StoredPrefix file ctx state facts) {args stores} (entry : Inputs.Fits args ctx) (fits : Facts.Fits facts args stores) :
    ∀ check ∈ (initializerChecks ctx facts result.rows).map Predicate.Check.path, check.InFragment := by
  obtain ⟨formed, checked, _⟩ := source.execute layout earlier original first bounded start entry fits
  intro check present
  obtain ⟨schema, member, rfl⟩ := List.mem_map.mp present
  exact List.all_eq_true.mp (initializerChecks_discharge formed checked) schema member

end Silver.ScalarFunctions.Initializers
