module

public import Silver.ProtectedReportSitesBlocks

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ReportSites
open Compose Predicate ApplicationPackages PackageBindings ScalarReadEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers ControlBlocks

set_option maxRecDepth 4096

open Compose.Expressions ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageInitializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open OrdinaryRuntime

attribute [local irreducible] unionCallees ReadEffects.complete OrdinarySource.scanned

namespace Target

def InPackageDeclaration (id : Nat) :
    (t : Initializers.Target) → t.Operand → List (Occurrence.Entry ExpressionActual) → Prop
  | .integer .., term, entries => Operand (.integer term) entries (.routine id)
  | .boolean .., term, entries => Operand (.boolean term) entries (.routine id)
  | _, _, _ => False

def InPrefix (id : Nat) (init : Initialization) : Prop :=
  (∃ d ∈ init.declarations, InPackageDeclaration id d.target d.rhs d.scope.entries) ∨
    ∃ row ∈ init.outputs, Expression (.routine id) row.input.value

/-- Return operands are taken at the source cursor reached by the full
statement traversal, using the actual catalogue for this ordinary row. -/
def InReturn (id : Nat) (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) : Prop :=
  let ctx := bodyContext h s
  h.item.kind = .function ∧ ∃ v,
    RoutineReturn.read file ctx h.catalog (OrdinarySource.scanned file h s).scan
      (CatalogDeclarations.lookup h.catalog ctx.arrayTypes) (initializerLengths file.prefixBytes ctx)
      (mark h) = some v ∧ Expression (.routine id) v.value

def InInstallation (file : OriginalFile) (h : PackageHeader) (i : OrdinaryRuntime.Installation) : Target → Prop
  | .routine id => InPrefix id i.code.init ∨ InBlock (.routine id) i.code.statements ∨ InReturn id file h i.ready
  | .runtime op => h.item.kind = .procedure ∧ InBlock (.runtime op) i.code.statements

theorem callee_left {id l} (present : Locking.HasCallee l id) (r : RoutineSet) :
    Locking.HasCallee (unionCallees l r) id :=
  ReadBy.union (x := .routine id) (ql := false) (qr := false) (.inl present)

theorem callee_right {id r} (l : RoutineSet) (present : Locking.HasCallee r id) :
    Locking.HasCallee (unionCallees l r) id :=
  ReadBy.union (x := .routine id) (ql := false) (qr := false) (.inr present)

private theorem declaration_callee {id} (ctx : ReadEffects.Context) (d : Initializers.Declaration)
    (site : InPackageDeclaration id d.target d.rhs d.scope.entries) :
    Locking.HasCallee d.packageCallees id := by
  rcases d with ⟨_, scope, target, rhs⟩
  cases target with
  | integer | boolean =>
    simp only [InPackageDeclaration] at site
    exact source_read site ctx
  | _ => exact False.elim site

theorem fold_callee {α} {id : Nat} (read : α → RoutineSet) (rows : List α) (before : RoutineSet)
    (site : Locking.HasCallee before id ∨ ∃ row ∈ rows, Locking.HasCallee (read row) id) :
    Locking.HasCallee (rows.foldl (fun prior row => unionCallees prior (read row)) before) id := by
  induction rows generalizing before with
  | nil => exact site.resolve_right (by rintro ⟨_, none, _⟩; contradiction)
  | cons head rest ih =>
    apply ih (unionCallees before (read head))
    rcases site with old | ⟨row, member, here⟩
    · exact .inl (callee_left old _)
    · rcases List.mem_cons.mp member with rfl | later
      · exact .inl (callee_right _ here)
      · exact .inr ⟨row, later, here⟩

theorem prefix_callee {init file c h locals ready text spec seeds p schema id}
    (source : OrdinarySource.PreludeSource init file c h locals ready text spec seeds p schema)
    (site : InPrefix id init) : Locking.HasCallee (input h ready).directCallees id := by
  change Locking.HasCallee (unionCallees ready.frame.directCallees ready.prefixCallees) id
  rw [source.frameCallees, source.callees, source.outputCallees]
  let ctx : ReadEffects.Context := ⟨h.context, h.catalog, none⟩
  rcases site with ⟨d, member, used⟩ | ⟨row, member, used⟩
  · exact callee_left (fold_callee Initializers.Declaration.packageCallees _ _
      (.inr ⟨d, member, declaration_callee ctx d used⟩)) _
  · exact callee_right _ (fold_callee (fun r : OutputPrefix.Row =>
      ReadEffects.directCallees r.input.value.term r.input.value.nested) _ _
        (.inr ⟨row, member, source_read used ctx⟩))

private theorem return_callee {file : OriginalFile} {length reader cells base} {h : PackageHeader} {ready returned id}
    (outside : h.inAction = false)
    (source : let calls := PackageReaders.completionCalls file length reader cells base
      Completion.checkedReturn calls file.prefixBytes h (Completion.context calls h ready)
        (Completion.bodyScan calls file.prefixBytes h ready) = some returned)
    (site : Locking.HasCallee (OrdinarySource.scanned file h ready).directCallees id ∨
      InReturn id file h ready) : Locking.HasCallee returned.directCallees id := by
  dsimp only at source
  rw [OrdinarySource.current_context outside, OrdinarySource.current_scan outside] at source
  unfold Completion.checkedReturn at source
  split at source
  · contradiction
  split at source
  · dsimp only at source
    split at source
    · contradiction
    · cases source
      rcases site with present | ⟨_, v, read, used⟩
      · exact callee_left present _
      · apply callee_right
        let ctx := bodyContext h ready
        change Locking.HasCallee (ClosedPhysical.returned file file.prefixBytes ctx
          (OrdinarySource.scanned file h ready).scan (mark h) h.catalog).reads.directCallees id
        unfold ClosedPhysical.returned
        rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
        simp only [RoutineReturn.native_projection, ctx, read, NativeInput.projected]
        exact operand_read used ⟨ctx, h.catalog, none⟩
  · rename_i procedure
    cases source
    exact site.resolve_right (fun h => procedure h.1)

private theorem header_slot {file : OriginalFile} {globals : ParserState} {prior : Metadata}
    (room : prior.completed < prior.routines.length) :
    let h := packageHeader file.prefixBytes globals prior
    h.index - 1 < h.signature.info.routines.length := by
  change prior.completed + 1 - 1 < (readSignature file.prefixBytes globals prior true).info.routines.length
  rw [Nat.add_one_sub_one, (readSignature_tables file.prefixBytes globals prior).lengths.2]
  exact room

def RowResult (r : Routine) : Target → Prop
  | .routine id => Locking.HasCallee r.directCallees id
  | .runtime op => r.kind = .procedure ∧ op ≠ .argument ∧ r.effectSummary.directUses.get op = true

/-- All statement rows, including those retained without a locking path,
are accounted for by the physical source walk and its installed footer. -/
theorem installation_row {file : OriginalFile} {length reader cells base}
    {i : OrdinaryRuntime.Installation} {workers globals prior specText specResult seeds env out x}
    (source : i.Original workers file (PackageReaders.completionCalls file length reader cells base)
      (ControlNative.PackageBody.ordinaryCalls file length reader cells base)
      globals prior specText specResult seeds env out)
    (outside : (packageHeader file.prefixBytes globals prior).inAction = false)
    (room : prior.completed < prior.routines.length)
    (site : InInstallation file (packageHeader file.prefixBytes globals prior) i x) :
    x.RowResult (out.info.routineAt out.info.completed) := by
  let h := packageHeader file.prefixBytes globals prior
  have slot := header_slot (file := file) (globals := globals) room
  have stored := source.metadata outside slot
  have block := (full_transfer (x := x) source.source.original.source (Locking.union_width _ _)).2
  cases x with
  | routine id =>
    change Locking.HasCallee (out.info.routineAt out.info.completed).directCallees id
    rw [stored.1]
    apply return_callee outside source.returned
    rcases site with initial | statement | result
    · exact .inl (block (.inl (.inr (prefix_callee source.prelude initial)))).callee
    · exact .inl (block (.inr statement)).callee
    · exact .inr result
  | runtime op =>
    obtain ⟨kind, statement⟩ := site
    refine ⟨?_, ?_, ?_⟩
    · rw [source.installed, i.result.installed_routine h globals slot]
      exact kind
    · rintro rfl
      exact no_argument _ statement
    · rw [(stored.2.2 kind).1, source.source.procedureScan kind]
      exact (block (.inr statement)).runtime

def InExpressionBody (body : CheckedBody) : Target → Prop
  | .routine id => Expression (.routine id) body.result.originalInput.value
  | .runtime _ => False

/-- The producer identifies the ordinal and the expression or statement
in its original source. The two antecedents here are physical parses.
The inventory supplies the actual selected parse for every active row. -/
def InRow (x : Target) (workers : ConditionNative.Reached.PhysicalWorkers) (file : OriginalFile)
    (calls : Completion.Calls) (declarationCalls : OrdinaryCalls) (text : Silver.Source)
    (spec : SpecificationResult) (seeds : List ConstantSeed) (row : RoutineRead) : Prop :=
  let globals := row.before.globals
  let info := row.before.info
  let h := packageHeader file.prefixBytes globals info
  if selected file.prefixBytes h then
    ∀ p valid frame body,
      readPackage file (fun _ _ => h.sourceReaders file p valid frame) globals info p = some body →
        x.InExpressionBody body
  else
    ∀ (env : Statements.Environment) (i : OrdinaryRuntime.Installation),
      i.Original workers file calls declarationCalls globals info text spec seeds env row.result →
        x.InInstallation file h i

private theorem expression_row {file : OriginalFile} {row : RoutineRead} {body : CheckedBody} {x : Target}
    (room : row.before.info.completed < row.before.info.routines.length)
    (installed : let h := packageHeader file.prefixBytes row.before.globals row.before.info
      row.result = h.finish row.before.globals body.after (h.bodyReads body))
    (site : x.InExpressionBody body) :
    x.RowResult (row.result.info.routineAt row.result.info.completed) := by
  cases x with
  | runtime => exact False.elim site
  | routine id =>
    let h := packageHeader file.prefixBytes row.before.globals row.before.info
    have slot := header_slot (file := file) (globals := row.before.globals) room
    have eq : row.result.info.routineAt row.result.info.completed =
        h.finishedItem body.after (h.bodyReads body) := by
      rw [installed]
      change (h.signature.info.routines.set (h.index - 1) (h.finishedItem body.after (h.bodyReads body))).getD
        (h.index - 1) {} = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self slot, Option.getD_some]
    rw [eq]
    change Expression (.routine id) body.result.originalInput.value at site
    exact operand_read site ⟨h.context, h.catalog, none⟩

theorem inventory_row {workers file length reader cells base text spec seeds p lib rows finalP final checks}
    (inventory : Inventory workers file (PackageReaders.completionCalls file length reader cells base)
      (ControlNative.PackageBody.ordinaryCalls file length reader cells base)
      text spec seeds p lib rows finalP final checks)
    (row : RoutineRead) (member : row ∈ rows)
    (room : row.before.info.completed < row.before.info.routines.length) {x : Target}
    (site : x.InRow workers file (PackageReaders.completionCalls file length reader cells base)
      (ControlNative.PackageBody.ordinaryCalls file length reader cells base) text spec seeds row) :
    x.RowResult (row.result.info.routineAt row.result.info.completed) := by
  induction inventory with
  | nil => contradiction
  | cons original _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · have read := original.checksSource
      dsimp only [InRow] at site
      dsimp only at read
      split at read
      · rename_i chosen
        rw [ite_eq_left chosen] at site
        obtain ⟨valid, frame, body, _, _, parsed, _, installed, _⟩ := read
        exact expression_row (file := file) room installed (site _ valid frame body parsed)
      · rename_i ordinary
        rw [ite_eq_right ordinary] at site
        obtain ⟨i, source, _⟩ := read
        exact installation_row source original.outside room (site _ i source)
    · exact ih later

end Target
end Silver.Packages.ProtectedObjects.ReportSites
