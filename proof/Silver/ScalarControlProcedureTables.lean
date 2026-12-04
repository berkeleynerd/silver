module

public import Silver.ScalarBasicStatementComposition
public import Silver.ScalarControlOrdinaryNative

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
open Predicate Packages ApplicationPackages ControlBlocks

structure ProcedureTables where
  locals : ProcedureBindings.Metadata
  library : PackageBindings.Metadata
  arrays : ArrayBindings.TypeEnvironment
  role : Visibility.Role

def Ordinary.Scope.tables (scope : Ordinary.Scope) : ProcedureTables :=
  ⟨scope.procedures, scope.catalog.library, scope.ctx.arrayTypes, scope.catalog.role⟩

def ProcedureTables.localScope (tables : ProcedureTables) : Prop :=
  tables.role = .main ∨ tables.role = .closedLocal

def ProcedureTables.libraryScope (tables : ProcedureTables) : Prop :=
  tables.role = .main ∨ tables.role = .packageRoutine

def ProcedureTables.selected (tables : ProcedureTables) : ProcedureCall.Statement → Prop
  | .localCall id payload =>
      let row := ProcedureBindings.signature tables.locals id
      tables.localScope ∧ 0 < id ∧ id ≤ tables.locals.items.length ∧
        payload.signature = ProcedureBindings.signatureModel tables.locals row tables.arrays ∧
        payload.summary = ProcedureEffects.ofMetadata row.effects
  | .libraryCall id payload routine =>
      let entry := tables.library.routineAt id
      tables.libraryScope ∧ 0 < id ∧ id ≤ tables.library.completed ∧ entry.kind = .procedure ∧
        entry.signature tables.library = .procedure payload.signature ∧
        routine = ⟨entry.signature tables.library, entry.effects tables.library⟩ ∧
        payload.summary = ProcedureEffects.ofMetadata entry.effectSummary

def ProcedureTables.selectedBlock (tables : ProcedureTables) : Block → Prop
  | .empty => True
  | .basic _ rest => tables.selectedBlock rest
  | .procedure call rest => tables.selected call ∧ tables.selectedBlock rest
  | .conditional _ yes no rest => tables.selectedBlock yes ∧ tables.selectedBlock no ∧ tables.selectedBlock rest
  | .iteration _ _ _ inner rest => tables.selectedBlock inner ∧ tables.selectedBlock rest

theorem ProcedureTables.selected_append {tables : ProcedureTables} {front back : Block}
    (a : tables.selectedBlock front) (b : tables.selectedBlock back) : tables.selectedBlock (front.append back) := by
  induction front with
  | empty => exact b
  | basic _ _ ih => exact ih a
  | procedure _ _ ih => exact ⟨a.1, ih a.2⟩
  | conditional _ _ _ _ _ _ ih => exact ⟨a.1, a.2.1, ih a.2.2⟩
  | iteration _ _ _ _ _ _ ih => exact ⟨a.1, ih a.2⟩

/-- The runtime at the resolved slot comes from the same completed declaration
as the native signature and both invalid-input effect bits. -/
def ProcedureTables.LocalSlot (tables : ProcedureTables) (locals : ScalarProcedures.LocalTable) (id : Nat) : Prop :=
  let row := ProcedureBindings.signature tables.locals id
  ∃ entry, locals.entry id = some entry ∧
    entry.signature = ProcedureBindings.signatureModel tables.locals row tables.arrays ∧
    entry.summary = ProcedureEffects.ofMetadata row.effects

structure ProcedureTables.Matches (tables : ProcedureTables) (env : Statements.Environment) : Prop where
  locals : tables.localScope → ∀ id, 0 < id → id ≤ tables.locals.items.length → tables.LocalSlot env.procedures id
  library : tables.libraryScope → ∀ id, 0 < id → id ≤ tables.library.completed → (tables.library.routineAt id).kind = .procedure →
    let row := tables.library.routineAt id
    Packages.lookupRoutine env.library.environment.signatures id = some (row.signature tables.library) ∧
      Packages.lookupRoutine env.library.effects id = some ⟨row.signature tables.library, row.effects tables.library⟩ ∧
      ∃ entry, env.library.procedureAt id = some entry ∧ .procedure entry.signature = row.signature tables.library ∧
        entry.summary = ProcedureEffects.ofMetadata row.effectSummary ∧ entry.effects = row.effects tables.library

theorem ProcedureTables.Matches.closed {tables : ProcedureTables} {env : Statements.Environment}
    (role : tables.role = .closedLocal)
    (locals : ∀ id, 0 < id → id ≤ tables.locals.items.length → tables.LocalSlot env.procedures id) :
    tables.Matches env where
  locals := fun _ => locals
  library := by intro visible; simp [ProcedureTables.libraryScope, role] at visible

theorem ProcedureTables.Matches.call {tables : ProcedureTables} {env} (lookups : tables.Matches env)
    {call : ProcedureCall.Statement} (resolved : tables.selected call) : call.Matches env := by
  cases call with
  | localCall id p =>
    obtain ⟨visible, positive, bound, signature, summary⟩ := resolved
    obtain ⟨entry, found, typed, describes⟩ := lookups.locals visible id positive bound
    exact ⟨entry, found, typed.trans signature.symm, describes.trans summary.symm⟩
  | libraryCall id p routine =>
    obtain ⟨visible, positive, bound, kind, signature, rfl, summary⟩ := resolved
    obtain ⟨native, effects, entry, found, typed, describes, writes⟩ := lookups.library visible id positive bound kind
    exact ⟨native.trans (congrArg some signature), effects, entry, found,
      RoutineSignature.procedure.inj (typed.trans signature), describes.trans summary.symm, writes⟩

theorem ProcedureTables.Matches.block {tables : ProcedureTables} {env} (lookups : tables.Matches env)
    {code : Block} (resolved : tables.selectedBlock code) : code.CallsMatch env := by
  induction code with
  | empty => trivial
  | basic _ _ ih => exact ih resolved
  | procedure _ _ ih => exact ⟨lookups.call resolved.1, ih resolved.2⟩
  | conditional _ _ _ _ y n t => exact ⟨y resolved.1, n resolved.2.1, t resolved.2.2⟩
  | iteration _ _ _ _ _ b t => exact ⟨b resolved.1, t resolved.2⟩

theorem selected_source {file} {s : ProcedureCallNative.Sources file} {site id p after}
    (source : ProcedureCall.Original s site id p after) :
    (ProcedureTables.mk site.locals site.catalog.library site.ctx.arrayTypes site.catalog.role).selected
      (ProcedureCall.originalStatement site p id) := by
  cases source with
  | @statement c out trace =>
    have resolved := ProcedureCallNative.original_signature trace.header
    have visible := (ProcedureCallNative.resolve_post trace.originBound
      ((ProcedureCallNative.resolve_iff trace.originBound).mpr trace.header)).2.2
    cases chosen : c.id with
    | localProcedure i =>
      rw [chosen] at resolved visible
      refine ⟨(decide_eq_true_eq.mp visible).1, resolved.1, resolved.2.1, resolved.2.2, ?_⟩
      change ProcedureEffects.ofMetadata c.item.effects = _
      rw [ProcedureCallNative.Invocation.item, ProcedureCallNative.Invocation.head, chosen]
      rfl
    | libraryProcedure i =>
      rw [chosen] at resolved visible
      refine ⟨(decide_eq_true_eq.mp visible).1, resolved.1, resolved.2.1, resolved.2.2.1, resolved.2.2.2, rfl, ?_⟩
      change ProcedureEffects.ofMetadata c.item.effects = _
      rw [ProcedureCallNative.Invocation.item, ProcedureCallNative.Invocation.head, chosen]
      rfl

theorem selected_leaf {file} {s : BasicStatement.Site file} {after layout} (original : BasicStatement.Original s after)
    (context : ProcedureCallNative.Context s.sources s.procedure) (frame : ProcedureCallNative.CallerFrame s.procedure layout) :
    ∃ block : Block, Composition file s.ctx.model s.catalog s.text.static layout s.text.lengths s.before block after ∧
      block.LoopScopes s.ctx.model ∧ block.LocalBinders layout ∧
      ((s.before.allowProcedureCalls = false ∨ (s.catalog.role = .closedLocal ∧ s.locals.items = [])) → block.NoProcedures) ∧
      (ProcedureTables.mk s.locals s.catalog.library s.ctx.model.arrayTypes s.catalog.role).selectedBlock block := by
  rcases original.leaf context frame with ⟨item, step⟩ | ⟨id, payload, source, call⟩
  · exact ⟨.basic item .empty, .basic step .empty, trivial, trivial, fun _ => trivial, trivial⟩
  · exact ⟨.procedure _ .empty, .procedure call .empty, trivial, trivial, fun disabled => (source.impossible disabled).elim,
      selected_source source, trivial⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
