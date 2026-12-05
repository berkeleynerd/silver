module

public import Silver.ScalarControlProcedureReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.BasicStatement
open Compose Predicate PackageBindings ApplicationPackages ControlBlocks ProcedureCallNative

/-- Assignment reaches the text reader only after the procedure resolver
declines that name. All other basic kinds enter their own branch directly. -/
def Site.early {file} (s : Site file) : Prop :=
  Basic.kind file.prefixBytes s.ctx.model s.before.scan = .assignment ∧ s.attempt.isSome = true

noncomputable def Site.block {file} (s : Site file) : Option Block := by
  classical
  exact if s.early then (readPayload s.sources s.procedure).map (fun (id, payload) =>
      .procedure (ProcedureCall.originalStatement s.procedure payload id) .empty)
    else if h : ∃ item, Statements.StepAt file s.ctx.model s.catalog s.text.static s.text.lengths s.before item s.read
    then some (.basic h.choose .empty) else none

private theorem early_of_original {file} {s : Site file} {id payload after}
    (source : ProcedureCall.Original s.sources s.procedure id payload after) : s.early := by
  generalize h : s.procedure = site at source
  cases source with
  | @statement c out trace =>
    obtain ⟨site, id, last⟩ := c
    change s.procedure = site at h
    subst site
    have chosen := (resolve_iff trace.originBound).mpr trace.header
    have enabled : s.procedure.before.allowProcedureCalls = true := trace.enabled
    exact ⟨trace.selected, by simp only [Site.attempt, attempt, ite_eq_left enabled, chosen, Option.map_some]; rfl⟩

theorem source_block {file} (s : Site file) (ready : s.text.Ready)
    (flow : s.sources.model [] s.ctx.model = s.ctx.model.flow) (arrays : s.ctx.model.ArraysReady file.prefixBytes)
    (accepted : s.read.scan.position ≠ 0) :
    (∃ item, Statements.StepAt file s.ctx.model s.catalog s.text.static s.text.lengths s.before item s.read ∧
      s.block = some (.basic item .empty)) ∨
    (∃ id payload, ProcedureCall.Original s.sources s.procedure id payload s.read ∧
      s.block = some (.procedure (ProcedureCall.originalStatement s.procedure payload id) .empty)) := by
  classical
  by_cases early : s.early
  · obtain ⟨selected, seen⟩ := early
    obtain ⟨out, returned⟩ := Option.isSome_iff_exists.mp seen
    have position : s.before.scan.position ≠ 0 := by
      intro zero
      apply accepted
      simp only [Site.read, Basic.dispatchBody, zero, ↓reduceIte]
      rfl
    have exactScan : s.read = out := by
      simp only [Site.read, Basic.dispatchBody, position, ↓reduceIte, Basic.selected_kind, selected, Site.arms, returned]
    obtain ⟨id, payload, source⟩ := ProcedureCall.original_of_attempt s.sources (site := s.procedure) rfl selected
      ready.start ready.bounded returned (exactScan ▸ accepted)
    refine .inr ⟨id, payload, exactScan ▸ source, ?_⟩
    rw [Site.block, ite_eq_left (show s.early from ⟨selected, seen⟩), source.payload_read]; rfl
  · cases of_success s ready flow arrays accepted with
    | @basic item step =>
      have existsItem : ∃ i, Statements.StepAt file s.ctx.model s.catalog s.text.static s.text.lengths s.before i s.read :=
        ⟨item, step⟩
      have same := (existsItem.choose_spec.unique step).1
      exact .inl ⟨item, step, by rw [Site.block, ite_eq_right early, dite_eq_left existsItem, same]⟩
    | procedure call => exact False.elim (early (early_of_original call))

end Silver.ScalarFunctions.Occurrence.Mixed.BasicStatement
