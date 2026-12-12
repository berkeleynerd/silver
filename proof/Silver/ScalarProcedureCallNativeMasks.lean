module

public import Silver.ScalarProcedureCallNativeEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages

private def masks (scan : ApplicationScan) : StateSet × StateSet := (scan.reads, scan.writes)

attribute [local irreducible] stateUnion Identity.hiddenReads Identity.hiddenWrites

theorem RowsAt.masks {s read id after first last before order entries parsed}
    (source : RowsAt s read id after first last before order entries parsed) :
    parsed.result.reads = entries.foldl (fun prior r => stateUnion prior r.actual.reads) before.result.reads ∧
      parsed.result.writes = before.result.writes := by
  induction source with
  | done => exact ⟨rfl, rfl⟩
  | next _ _ ih => exact ih

private theorem guards_preserve_masks {s : Site} {read id after slots rows initial order final}
    (accepted : s.checkRows read id after slots rows initial order = some final) : masks final = masks initial := by
  induction order generalizing initial with
  | nil => cases Option.some.inj accepted; rfl
  | cons i tail ih =>
    obtain ⟨mid, one, later⟩ := Option.bind_eq_some_iff.mp accepted
    rw [ih later]
    unfold Site.checkRow at one
    dsimp only at one
    split at one
    · cases one
    · split at one
      · split at one
        · cases one
        · split at one
          · cases one
          · cases Option.some.inj one; rfl
      · cases Option.some.inj one; rfl

private theorem reset_masks (s : Site) (bits : StateSet) (initial : ApplicationScan) (i : Nat) :
    masks (s.resetState bits initial i) = masks initial := by
  unfold Site.resetState
  dsimp only
  split
  · split <;> rfl
  · rfl

private theorem reset_fold_masks (s : Site) (bits : StateSet) (indices : List Nat) (initial : ApplicationScan) :
    masks (indices.foldl (s.resetState bits) initial) = masks initial := by
  induction indices generalizing initial with
  | nil => rfl
  | cons i more ih => rw [List.foldl_cons, ih, reset_masks]

private theorem finish_masks (c : Invocation) (parsed : Frame) (checked : ApplicationScan) :
    masks (c.finish parsed checked) = (stateUnion checked.reads (c.id.hiddenReads c.site.catalog.library),
      stateUnion checked.writes parsed.writes) := by
  unfold Invocation.finish
  dsimp only
  cases id : c.id with
  | localProcedure => rfl
  | libraryProcedure i =>
    let initial : ApplicationScan := {c.applyEffects checked with
      reads := stateUnion checked.reads ((Identity.libraryProcedure i).hiddenReads c.site.catalog.library)
      writes := stateUnion checked.writes parsed.writes
      directCallees := checked.directCallees.set (i - 1) true}
    exact reset_fold_masks c.site parsed.writes (List.range' 1 c.site.catalog.library.states.length) initial

/-- The original result accumulates each written actual's reads, then the callee
reads. Its output mask retains the incoming writes and the complete call writes. -/
theorem CallAt.mask_equations {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) :
    result.reads = stateUnion (entries.foldl (fun prior r => stateUnion prior r.actual.reads) c.site.before.reads)
        (c.id.hiddenReads c.site.catalog.library) ∧
      result.writes = stateUnion c.site.before.writes parsed.writes := by
  have initial : masks start.result = masks c.site.before := by cases source.opening <;> rfl
  have same := guards_preserve_masks source.guardFold
  have endMasks : masks result = _ := source.finished ▸ finish_masks c parsed checked
  have reads := (congrArg Prod.fst same).trans (source.traversal.masks.1.trans
    (congrArg (fun base => entries.foldl (fun prior r => stateUnion prior r.actual.reads) base) (congrArg Prod.fst initial)))
  have writes := (congrArg Prod.snd same).trans (source.traversal.masks.2.trans (congrArg Prod.snd initial))
  exact ⟨(congrArg Prod.fst endMasks).trans (congrArg (fun r => stateUnion r (c.id.hiddenReads c.site.catalog.library)) reads),
    (congrArg Prod.snd endMasks).trans (congrArg (fun w => stateUnion w parsed.writes) writes)⟩

theorem RowsAt.callees {s read id after first last before order entries parsed}
    (source : RowsAt s read id after first last before order entries parsed) :
    parsed.result.directCallees =
      entries.foldl (fun prior r => unionCallees prior r.actual.directCallees) before.result.directCallees := by
  induction source with
  | done => rfl
  | next _ _ ih => exact ih

private theorem guards_preserve_callees {s : Site} {read id after slots rows initial order final}
    (accepted : s.checkRows read id after slots rows initial order = some final) :
    final.directCallees = initial.directCallees := by
  induction order generalizing initial with
  | nil => cases Option.some.inj accepted; rfl
  | cons i tail ih =>
    obtain ⟨mid, one, later⟩ := Option.bind_eq_some_iff.mp accepted
    rw [ih later]
    unfold Site.checkRow at one
    dsimp only at one
    split at one
    · cases one
    · split at one
      · split at one
        · cases one
        · split at one
          · cases one
          · cases Option.some.inj one; rfl
      · cases Option.some.inj one; rfl

private theorem reset_callees (s : Site) (bits : StateSet) (initial : ApplicationScan) (i : Nat) :
    (s.resetState bits initial i).directCallees = initial.directCallees := by
  unfold Site.resetState
  dsimp only
  split
  · split <;> rfl
  · rfl

private theorem reset_fold_callees (s : Site) (bits : StateSet) (indices : List Nat) (initial : ApplicationScan) :
    (indices.foldl (s.resetState bits) initial).directCallees = initial.directCallees := by
  induction indices generalizing initial with
  | nil => rfl
  | cons i more ih => rw [List.foldl_cons, ih, reset_callees]

private theorem finish_callees (c : Invocation) (parsed : Frame) (checked : ApplicationScan) :
    (c.finish parsed checked).directCallees =
      match c.id with
      | .localProcedure _ => checked.directCallees
      | .libraryProcedure i => checked.directCallees.set (i - 1) true := by
  unfold Invocation.finish
  dsimp only
  cases id : c.id with
  | localProcedure => rfl
  | libraryProcedure i =>
    let initial : ApplicationScan := {c.applyEffects checked with
      reads := stateUnion checked.reads ((Identity.libraryProcedure i).hiddenReads c.site.catalog.library)
      writes := stateUnion checked.writes parsed.writes
      directCallees := checked.directCallees.set (i - 1) true}
    exact reset_fold_callees c.site parsed.writes (List.range' 1 c.site.catalog.library.states.length) initial

/-- The physical actual traversal contributes every nested expression call.
The package procedure contributes its own resolved declaration identity once;
the callee's transitive calls do not become direct edges of this caller. -/
theorem CallAt.callee_equation {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) :
    let actuals := entries.foldl (fun prior r => unionCallees prior r.actual.directCallees) c.site.before.directCallees
    result.directCallees = match c.id with
      | .localProcedure _ => actuals
      | .libraryProcedure i => actuals.set (i - 1) true := by
  have initial : start.result.directCallees = c.site.before.directCallees := by cases source.opening <;> rfl
  have checkedCallees := (guards_preserve_callees source.guardFold).trans source.traversal.callees
  rw [initial] at checkedCallees
  rw [source.finished, finish_callees, checkedCallees]
  rfl

theorem CallAt.callee_width {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result)
    (prior : c.site.before.directCallees.length = maxRoutines) :
    result.directCallees.length = maxRoutines := by
  have foldWidth (rows : List Written) (before : RoutineSet) (width : before.length = maxRoutines) :
      (rows.foldl (fun bits r => unionCallees bits r.actual.directCallees) before).length = maxRoutines := by
    induction rows generalizing before with
    | nil => exact width
    | cons row rest ih =>
      exact ih _ (by simp only [unionCallees, List.length_map, List.length_range])
  rw [source.callee_equation]
  cases c.id <;> simpa only [List.length_set] using foldWidth entries c.site.before.directCallees prior

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
