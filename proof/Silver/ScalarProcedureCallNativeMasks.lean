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
      writes := stateUnion checked.writes parsed.writes}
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

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
