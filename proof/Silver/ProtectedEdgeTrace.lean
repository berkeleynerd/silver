module

public import Silver.ProtectedEdgeMasks

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Locking
open Compose Predicate ApplicationPackages PackageBindings
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ControlNative ProcedureCallNative

set_option maxRecDepth 4096

attribute [local irreducible] unionCallees ReadEffects.complete

variable {info : Metadata} {caller : Caller}

private theorem text_edges {file} {s : TextAssignment.Site file} {p after}
    (source : TextAssignment.At s p after) :
    EdgeTransfer info caller s.before.directCallees after.directCallees True := by
  rw [source.fields.1]
  simp only [TextAssignment.Payload.updated, TextAssignment.Native.written, ApplicationScan.withReadEffect,
    ScalarReadEffects.unionReads]
  cases p.form with
  | whole | character => exact EdgeTransfer.union _ _
  | element => exact (EdgeTransfer.union _ _).skip (EdgeTransfer.union _ _)

/-- Main can also write text and arrays. These steps, the output operations
and null/rejection statements must preserve all earlier potential callees. -/
private theorem basic_edges {file ctx catalog static lengths before item after}
    (source : Statements.StepAt file ctx catalog static lengths before item after) :
    EdgeTransfer info caller before.directCallees after.directCallees (BasicEdges info caller item) := by
  cases source with
  | null => exact EdgeTransfer.same _
  | reject original => rw [original.callees]; exact EdgeTransfer.same _
  | textAssignment original _ => exact text_edges original
  | output original _ _ _ => rw [original.callees]; exact EdgeTransfer.union _ _
  | @arrayAssignment r _ _ _ _ _ progress =>
    rw [Basic.finish, ite_eq_right (Nat.not_le_of_gt progress)]
    exact EdgeTransfer.union _ _
  | @assignment rhs _ _ _ _ _ _ _ accepted progress =>
    let text := file.prefixBytes
    let raw := rhs.finish text ctx catalog before
    have scan : raw.scan = rhs.scan text ctx before.scan := by
      unfold raw Assignments.Rhs.finish
      rw [ite_eq_right accepted]
    have forward : before.scan.position < (bodyToken text raw.scan (.symbol ";")).position := by rwa [scan]
    rw [Basic.finish, ite_eq_right (Nat.not_le_of_gt forward), Assignments.Rhs.finish, ite_eq_right accepted]
    exact EdgeTransfer.scalar before.directCallees ⟨ctx, catalog, none⟩ rhs.expression

private theorem getter_edges {file site call} (source : ApplicationBasic.GetterReading (file := file) site call) :
    EdgeTransfer info caller site.before.directCallees (ApplicationBasic.getterResult site).directCallees
      (BasicEdges info caller (ApplicationBasic.getterStatement site call)) := by
  have reads := congrArg ScalarReadEffects.ReadEffect.directCallees source.readEffect
  change (ApplicationBasic.getterResult site).directCallees = _ at reads
  rw [reads]
  exact EdgeTransfer.scalar site.before.directCallees ⟨site.ctx.model, site.catalog, none⟩
    (ApplicationBasic.getterRhs site call).expression

private theorem actuals (entries : List Written) (before : RoutineSet) :
    EdgeTransfer info caller before
      (entries.foldl (fun prior row => unionCallees prior row.actual.directCallees) before) True := by
  induction entries generalizing before with
  | nil => exact EdgeTransfer.same _
  | cons head tail ih =>
    exact (EdgeTransfer.union before head.actual.directCallees).skip (ih _)

/-- Both procedure entry routes use the same original header and argument
fold. The resolved library identity is positive and within the fixed table. -/
private theorem call_edges {file} {s : Sources file} {c : Invocation} {out}
    (context : ProcedureCallNative.Context s c.site) (trace : CallTrace s c out) :
    EdgeTransfer info caller c.site.before.directCallees out.directCallees
      (ProcedureEdges info caller (ProcedureCall.originalStatement c.site (c.payload s trace.parsed.rows) c.id)) := by
  have signature := original_signature (c := c) trace.header
  have equation := trace.callees
  dsimp only at equation
  rw [equation]
  have arguments := actuals (info := info) (caller := caller) trace.entries c.site.before.directCallees
  cases chosen : c.id with
  | localProcedure => exact arguments
  | libraryProcedure id =>
    rw [chosen] at signature
    have bound : id ≤ maxRoutines := Nat.le_trans signature.2.1 context.library.2.2.2.2.2.2.1
    exact arguments.skip (EdgeTransfer.procedure _ id signature.1 bound)

private theorem procedure_edges {file} {s : Sources file} {site id payload out}
    (source : ProcedureCall.Original s site id payload out) (context : ProcedureCallNative.Context s site) :
    EdgeTransfer info caller site.before.directCallees out.directCallees
      (ProcedureEdges info caller (ProcedureCall.originalStatement site payload id)) := by
  cases source with
  | statement trace => exact call_edges context trace.callTrace

private theorem header_edges {file} {s : Loop.Site file} {r header} (source : Loop.Checks s header r) :
    EdgeTransfer info caller s.before.directCallees (s.enter r).directCallees True := by
  have input : (s.enter r).directCallees = (Loop.readEffect s header).directCallees :=
    congrArg ApplicationScan.directCallees source.input
  rw [input]
  cases header with
  | counted => exact EdgeTransfer.union _ _
  | range | array => exact EdgeTransfer.same _

/-- Reconstruct every potential getter and procedure edge from the actual
mask trace of a full Main or package body. The traversal of the two arms
and the loop body is unconditional, even when evaluation skips them. -/
theorem block_edges {file ctx catalog bodies lengths initial code final}
    (source : Application.FullMaskTrace file ctx catalog bodies lengths initial code final) :
    EdgeTransfer info caller initial.directCallees final.directCallees (BlockEdges info caller code) := by
  induction source with
  | empty => exact EdgeTransfer.same _
  | basic head _ _ tail => exact (basic_edges head).sequence tail
  | procedure head context _ tail => exact (procedure_edges head context).sequence tail
  | getter head _ tail => exact (getter_edges head).sequence tail
  | @acquiring site layout id after trace _ _ head _ tail =>
    exact (call_edges head.context trace).sequence tail
  | conditional _ _ _ _ yes no tail =>
    exact (EdgeTransfer.union _ _).skip (yes.sequence (no.sequence tail))
  | iteration checks _ _ _ _ _ inside tail =>
    exact (header_edges checks).skip (inside.sequence tail)

end Silver.Packages.ProtectedObjects.Locking
