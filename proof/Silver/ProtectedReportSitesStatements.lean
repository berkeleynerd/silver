module

public import Silver.ProtectedReportSitesSyntax
public import Silver.ScalarControlLeafAgreement

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ReportSites
open Compose Predicate ApplicationPackages PackageBindings ScalarReadEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers ControlBlocks

set_option maxRecDepth 4096

namespace Target
open ControlNative ProcedureCallNative

attribute [local irreducible] unionCallees ReadEffects.complete ProcedureCallNative.run

variable {x : Target}

theorem Transfer.operand (x : Target) (d : DirectFields) (ctx : ReadEffects.Context) (e : ReadExpression) :
    x.Transfer d (d.withReads (ReadEffects.complete ctx e.term e.nested)) (x.Expression e) :=
  Transfer.read d _ (fun site => operand_read site ctx)

theorem Transfer.text (x : Target) (d : DirectFields) (ctx : ReadEffects.Context) (v : Mixed.Parsed TextReading) :
    x.Transfer d (d.withReads (OutputStatement.textReads ctx v)) (x.TextOperand v) :=
  Transfer.read d _ (fun site => text_read site ctx)

theorem Transfer.pair {l r : ReadEffect} {P Q : Prop} (d : DirectFields)
    (left : P → x.ReadBy l.queriesValidity l.directCallees)
    (right : Q → x.ReadBy r.queriesValidity r.directCallees) :
    x.Transfer d (d.withReads (unionReads l r)) (P ∨ Q) :=
  Transfer.read d _ (fun site => ReadBy.union (site.imp left right))

private theorem index_transfer (x : Target) (d : DirectFields) (origin : ReadEffects.Context)
    (prev : ReadEffect) (q : prev.queriesValidity = d.queries) (c : prev.directCallees = d.callees)
    (form : TextAssignment.Form) :
    let e := form.priorReads origin prev
    x.Transfer d ⟨d.uses, e.queriesValidity, e.directCallees⟩ (x.Index form) := by
  cases form with
  | whole | character =>
    simp only [TextAssignment.Form.priorReads, q, c]
    exact Transfer.same _ _
  | element i =>
    simp only [TextAssignment.Form.priorReads, unionReads, q, c]
    exact Transfer.read d (ReadEffects.complete origin (.integer i.term) i.parsed.value.entries)
      (fun site => operand_read site origin)

private theorem text_transfer {file} {s : TextAssignment.Site file} {p after}
    (source : TextAssignment.At s p after) :
    x.Transfer (directFields s.before) (directFields after) (x.Basic (.textAssignment p)) := by
  rw [source.fields.1]
  exact (index_transfer x (directFields s.before) s.origin s.before.readEffect rfl rfl p.form).sequence
    (Transfer.text x _ s.origin p.value)

private theorem retained_uses {text ctx scan} {rhs : Assignments.Rhs}
    (ok : (rhs.scan text ctx scan).position ≠ 0) :
    (rhs.scan text ctx scan).directUses = scan.directUses := by
  cases rhs <;> simp only [Assignments.Rhs.scan, Assignments.integerScan, Assignments.booleanScan] at ok ⊢ <;>
    split at ok <;> rename_i h <;> first | exact (ok rfl).elim | rw [ite_eq_right h]

theorem basic_transfer {file ctx catalog static lengths before item after}
    (source : Statements.StepAt file ctx catalog static lengths before item after) :
    x.Transfer (directFields before) (directFields after) (x.Basic item) := by
  cases source with
  | null => exact Transfer.same _ _
  | reject original =>
    rw [original.result, Basic.finish, ite_eq_right (Nat.not_le.mpr original.progress)]
    exact Transfer.operation x (directFields before) .reject
  | textAssignment original _ => exact text_transfer original
  | @output p _ original _ _ _ =>
    rw [original.successor]
    exact (Transfer.operation x (directFields before) p.op.operation).sequence
      (Transfer.text x _ ⟨ctx, catalog, none⟩ p.operand)
  | @arrayAssignment r _ _ _ _ _ progress =>
    rw [Basic.finish, ite_eq_right (Nat.not_le_of_gt progress)]
    let origin : ReadEffects.Context := ⟨ctx, catalog, none⟩
    let read := fun e : ReadExpression => ReadEffects.complete origin e.term e.nested
    exact Transfer.pair (l := read r.payload.subscript.value) (r := read r.value.value)
      (directFields before) (fun site => operand_read site origin) (fun site => operand_read site origin)
  | @assignment rhs _ _ _ _ _ _ _ accepted progress =>
    let text := file.prefixBytes
    let raw := rhs.finish text ctx catalog before
    have scan : raw.scan = rhs.scan text ctx before.scan := by
      unfold raw Assignments.Rhs.finish
      rw [ite_eq_right accepted]
    have forward : before.scan.position < (bodyToken text raw.scan (.symbol ";")).position := by rwa [scan]
    rw [Basic.finish, ite_eq_right (Nat.not_le_of_gt forward), Assignments.Rhs.finish, ite_eq_right accepted]
    simp only [directFields, bodyToken, retained_uses accepted]
    exact Transfer.operand x (directFields before) ⟨ctx, catalog, none⟩ rhs.expression

theorem getter_transfer {file site call}
    (source : ApplicationBasic.GetterReading (file := file) site call) :
    x.Transfer (directFields site.before) (directFields (ApplicationBasic.getterResult site))
      (x.Basic (ApplicationBasic.getterStatement site call)) := by
  have fields := congrArg (fun r : ReadEffect => DirectFields.mk
    site.before.scan.directUses r.queriesValidity r.directCallees) source.readEffect
  change directFields (ApplicationBasic.getterResult site) = _ at fields
  rw [fields]
  exact Transfer.operand x (directFields site.before) ⟨site.ctx.model, site.catalog, none⟩
    (ApplicationBasic.getterRhs site call).expression

theorem Transfer.procedure (x : Target) (d : DirectFields) (id : Nat) (positive : 0 < id)
    (bound : id ≤ maxRoutines) :
    x.Transfer d {d with callees := d.callees.set (id - 1) true} (x = .routine id) := by
  intro width
  refine ⟨(List.length_set ..).trans width, ?_⟩
  have selected : Locking.HasCallee (d.callees.set (id - 1) true) id := by
    refine ⟨positive, bound, ?_⟩
    simp only [RoutineSet.get, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by omega : id - 1 < d.callees.length), Option.getD_some]
  rintro ((old | prior) | rfl)
  · exact .inl old
  · right
    cases x with
    | runtime => exact prior
    | routine other =>
      by_cases same : id = other
      · exact same ▸ selected
      · have inside := prior.1
        have distinct : id - 1 ≠ other - 1 := by omega
        refine ⟨inside, prior.2.1, ?_⟩
        change RoutineSet.get (d.callees.set (id - 1) true) other = true
        simpa only [RoutineSet.get, List.getD_eq_getElem?_getD,
          List.getElem?_set_ne distinct] using prior.2.2
  · exact .inr selected

private def argumentFields (d : DirectFields) (watched : Bool) (entries : List Written) : DirectFields :=
  ⟨d.uses, (entries.foldl ArgumentReads.add ⟨watched, d.queries⟩).queriesValidity,
    entries.foldl (fun prior row => unionCallees prior row.actual.directCallees) d.callees⟩

private theorem actual_transfer (x : Target) (d : DirectFields) (watch : Bool) (rows : List Written) :
    x.Transfer d (argumentFields d watch rows)
      (∃ r ∈ rows, x.ReadBy r.actual.queriesValidity r.actual.directCallees) := by
  induction rows generalizing d watch with
  | nil =>
    intro width
    exact ⟨width, fun site => site.resolve_right (by rintro ⟨_, none, _⟩; contradiction)⟩
  | cons head tail ih =>
    let e : ReadEffect :=
      { noReads with queriesValidity := head.actual.queriesValidity, directCallees := head.actual.directCallees }
    let next := d.withReads e
    have step : x.Transfer d next (x.ReadBy head.actual.queriesValidity head.actual.directCallees) :=
      Transfer.read d e (fun h => h)
    have proof := step.sequence (ih next (watch || head.actual.watchedObject))
    intro width
    refine ⟨(proof width).1, fun site => (proof width).2 ?_⟩
    rcases site with prior | ⟨r, member, present⟩
    · exact .inl prior
    · rcases List.mem_cons.mp member with rfl | later
      · exact .inr (.inl present)
      · exact .inr (.inr ⟨r, later, present⟩)

private theorem arguments_transfer {file} {s : Sources file} {c : Invocation} {out}
    (context : ProcedureCallNative.Context s c.site) (trace : CallTrace s c out) :
    x.Transfer (directFields c.site.before)
      (argumentFields (directFields c.site.before) c.site.before.watchedObject trace.entries)
      (x.Arguments (c.payload s trace.parsed.rows)) := by
  intro width
  have proof := actual_transfer x (directFields c.site.before) c.site.before.watchedObject trace.entries width
  refine ⟨proof.1, fun site => proof.2 ?_⟩
  rcases site with prior | ⟨first, a, member, used⟩
  · exact .inl prior
  · obtain ⟨i, active, parsed⟩ := List.mem_filterMap.mp member
    have slot := trace.call.original_slots s context trace.headStart trace.headBound i active
    have read := slot.expression_row parsed
    obtain ⟨r, written, _, installed, _⟩ := trace.call.formals active
    refine .inr ⟨r, written, ?_⟩
    rw [← installed, read]
    exact operand_read used ⟨c.site.ctx, c.site.catalog, none⟩

/-- The hidden effects of the resolved procedure do not enter the caller's
direct-use mask. All its written arguments do, in their physical order. -/
theorem call_transfer {file} {s : Sources file} {c : Invocation} {out}
    (context : ProcedureCallNative.Context s c.site) (trace : CallTrace s c out) :
    x.Transfer (directFields c.site.before) (directFields out)
      (x.Procedure (ProcedureCall.originalStatement c.site (c.payload s trace.parsed.rows) c.id)) := by
  have signature := original_signature (c := c) trace.header
  have arguments := arguments_transfer (x := x) context trace
  have uses : out.scan.directUses = c.site.before.scan.directUses :=
    (congrArg (fun s : ApplicationScan => s.scan.directUses) trace.semicolon).trans
      (congrArg EffectFields.directUses trace.call.transfer.1)
  have query : out.queriesValidity =
      (trace.entries.foldl ArgumentReads.add (argumentReads c.site.before)).queriesValidity :=
    (congrArg ApplicationScan.queriesValidity trace.semicolon).trans
      (congrArg ArgumentReads.queriesValidity trace.call.transfer.2)
  have equation := trace.callees
  dsimp only at equation
  unfold directFields
  rw [uses, query, equation]
  cases chosen : c.id with
  | localProcedure => exact arguments
  | libraryProcedure id =>
    rw [chosen] at signature
    have bound : id ≤ maxRoutines := Nat.le_trans signature.2.1 context.library.2.2.2.2.2.2.1
    exact arguments.sequence (Transfer.procedure _ _ id signature.1 bound)

private theorem original_transfer {file} {s : Sources file} {site id payload out}
    (source : ProcedureCall.Original s site id payload out) (context : ProcedureCallNative.Context s site) :
    x.Transfer (directFields site.before) (directFields out)
      (x.Procedure (ProcedureCall.originalStatement site payload id)) := by
  cases source with
  | statement trace => exact call_transfer context trace.callTrace

theorem procedure_transfer {file ctx catalog static layout before call after}
    (source : ProcedureCall.At file ctx catalog static layout before call after) :
    x.Transfer (directFields before) (directFields after) (x.Procedure call) := by
  cases source with
  | original original context _ _ _ => exact original_transfer original context

end Target
end Silver.Packages.ProtectedObjects.ReportSites
