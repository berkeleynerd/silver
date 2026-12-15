module

public import Silver.ScalarProcedureCallNativeCall

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Predicate PackageBindings ApplicationPackages

/-- The fields in the Static postcondition of Procedure_Call. Operand reads
have a separate owner and are recovered from the written argument order. -/
structure EffectFields where
  path : PathFacts.Context
  directUses : Names.OperationSet
  calledUses : Names.OperationSet
  outputOnInvalid : Bool
  output : Bool

def effectFields (s : ApplicationScan) : EffectFields :=
  ⟨s.scan.facts.path, s.scan.directUses, s.scan.calledUses, s.scan.outputOnInvalid, s.scan.output⟩

/-- Reads of an actual are charged to the owning caller. Retrieving the
callee's hidden state reads does not add another direct validity observation. -/
structure ArgumentReads where
  watchedObject : Bool
  queriesValidity : Bool
  deriving DecidableEq, Repr

def argumentReads (s : ApplicationScan) : ArgumentReads := ⟨s.watchedObject, s.queriesValidity⟩

def ArgumentReads.add (seen : ArgumentReads) (r : Written) : ArgumentReads :=
  ⟨seen.watchedObject || r.actual.watchedObject, seen.queriesValidity || r.actual.queriesValidity⟩

def EffectFields.afterCall (f : EffectFields) (incoming : PathFacts.Context)
    (effects : ProcedureBindings.EffectSummary) : EffectFields where
  path := (ProcedureEffects.ofMetadata effects).afterCall f.path
  directUses := f.directUses
  calledUses := f.calledUses.union effects.transitiveUses
  outputOnInvalid := f.outputOnInvalid || (ProcedureEffects.ofMetadata effects).outputAt incoming
  output := f.output || effects.transitiveUses.mayOutput

private def observed (s : ApplicationScan) := (effectFields s, argumentReads s)

private theorem traversal_fields {s read id after first last start order entries parsed}
    (traversal : RowsAt s read id after first last start order entries parsed) :
    effectFields parsed.result = effectFields start.result ∧
      argumentReads parsed.result = entries.foldl ArgumentReads.add (argumentReads start.result) := by
  induction traversal with
  | done => exact ⟨rfl, rfl⟩
  | next _ _ ih =>
    simpa only [Frame.install, effectFields, argumentReads, ArgumentReads.add, List.foldl_cons] using ih

private theorem writable_fields (s : Site) (id : Identity) (after slot : Nat)
    (a : Actual) (scan : ApplicationScan) :
    observed (s.updateWritable id after slot a scan) = observed scan := by
  by_cases scalar : a.target.scalar ≠ 0 <;>
    simp [Site.updateWritable, scalar, observed, effectFields, argumentReads, ActiveFlow.replace_path]

private theorem guarded_fields {s : Site} {read id after slots rows initial order final}
    (accepted : s.checkRows read id after slots rows initial order = some final) : observed final = observed initial := by
  induction order generalizing initial with
  | nil => cases Option.some.inj accepted; rfl
  | cons i rest ih =>
    obtain ⟨next, one, later⟩ := Option.bind_eq_some_iff.mp accepted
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
          · cases Option.some.inj one; exact writable_fields ..
      · cases Option.some.inj one; rfl

private theorem reset_fields (s : Site) (writes : StateSet) (initial : ApplicationScan) (slot : Nat) :
    observed (s.resetState writes initial slot) = observed initial := by
  unfold Site.resetState
  dsimp only
  split
  · split
    · rfl
    · simp only [observed, effectFields, argumentReads, ActiveFlow.replace_path]
  · rfl

private theorem reset_fold_fields (s : Site) (writes : StateSet) (slots : List Nat) (initial : ApplicationScan) :
    observed (slots.foldl (s.resetState writes) initial) = observed initial := by
  induction slots generalizing initial with
  | nil => rfl
  | cons slot rest ih => rw [List.foldl_cons, ih, reset_fields]

private theorem finish_fields (c : Invocation) (parsed : Frame) (checked : ApplicationScan) :
    observed (c.finish parsed checked) =
      ((effectFields checked).afterCall c.site.before.scan.facts.path c.item.effects, argumentReads checked) := by
  unfold Invocation.finish
  dsimp only
  cases id : c.id with
  | localProcedure => rfl
  | libraryProcedure i =>
    let initial : ApplicationScan := {c.applyEffects checked with
      reads := stateUnion checked.reads ((Identity.libraryProcedure i).hiddenReads c.site.catalog.library)
      writes := stateUnion checked.writes parsed.writes
      directCallees := checked.directCallees.set (i - 1) true}
    exact reset_fold_fields c.site parsed.writes (List.range' 1 c.site.catalog.library.states.length) initial

theorem CallAt.transfer {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) :
    effectFields result = (effectFields c.site.before).afterCall c.site.before.scan.facts.path c.item.effects ∧
      argumentReads result = entries.foldl ArgumentReads.add (argumentReads c.site.before) := by
  have startAt : start.result = c.site.before := by cases source.opening <;> rfl
  have args := traversal_fields source.traversal
  rw [startAt] at args
  have guards := guarded_fields source.guardFold
  have finish := source.finished ▸ finish_fields c parsed checked
  have checkedFields := (congrArg Prod.fst guards).trans args.1
  exact ⟨(congrArg Prod.fst finish).trans
      (congrArg (fun f : EffectFields => f.afterCall c.site.before.scan.facts.path c.item.effects) checkedFields),
    (congrArg Prod.snd finish).trans ((congrArg Prod.snd guards).trans args.2)⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
