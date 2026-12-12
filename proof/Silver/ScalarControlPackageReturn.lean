module

public import Silver.ScalarControlPackageBlock

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Predicate Compose Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageSourceEffects EffectSummaries
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers ControlBlocks

/-- Both callbacks operate on the same packed source and declaration tables.
Package locals and output-prefix initialization are supplied by their own readers. -/
noncomputable def withControl (file : OriginalFile) (calls : OrdinaryCalls) : OrdinaryCalls :=
  {calls with tail := tail file, returned := ClosedPhysical.returned file}

def resultCells (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) (prior : Prefix)
    (value : ParsedInput ReadExpression) : List Cell :=
  ReadEffects.Footprint.complete (layout file.prefixBytes.length h.signature.info (bodyContext h s))
    prior.reads value.value.term value.value.nested

structure ResultAt (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) (static : Bodies) (env : Statements.Environment)
    (scanned : ApplicationScan) (code : Block) (arm : ArmResult) (value : ParsedInput ReadExpression) : Prop where
  original : Mixed.Ordinary.TailAt file (bodyContext h s) h.catalog static (layout file.prefixBytes.length h.signature.info (bodyContext h s))
    (initializerLengths file.prefixBytes (bodyContext h s)) (input h s) ⟨code, value⟩ scanned (mark h)
  reads : ∀ cell ∈ resultCells file h s env.functions value, cell ∈ h.signature.info.effectCells arm.reads
  readOnly : arm.writes = emptyStateSet

section ReturnReading

attribute [local irreducible] stateUnion Metadata.effectCells ReadEffects.complete

private theorem function_return {c : OrdinaryCalls} {text h catalog ctx scanned returned}
    (read : checkedReturn c text catalog h ctx scanned = some returned) (kind : h.item.kind = .function) :
    let value := c.returned text ctx scanned.scan (mark h) catalog
    let last := c.primitives.takeToken text value.after (.symbol ";")
    scanned.scan.position ≠ 0 ∧ last ≠ 0 ∧ returned.reads = stateUnion scanned.reads value.reads.stateReads ∧
      returned.writes = scanned.writes ∧ scanned.writes = emptyStateSet := by
  let value := c.returned text ctx scanned.scan (mark h) catalog
  let last := c.primitives.takeToken text value.after (.symbol ";")
  let result : ApplicationScan := {scanned with
    scan := {scanned.scan with position := last}
    reads := stateUnion scanned.reads value.reads.stateReads
    watchedObject := scanned.watchedObject || value.reads.watchedObject
    queriesValidity := scanned.queriesValidity || value.reads.queriesValidity
    directCallees := unionCallees scanned.directCallees value.reads.directCallees}
  change (if scanned.scan.position = 0 then none else if h.item.kind = .function then
    (if last = 0 ∨ scanned.writes ≠ emptyStateSet then none else some result) else some scanned) = some returned at read
  by_cases zero : scanned.scan.position = 0
  · rw [ite_eq_left zero] at read
    contradiction
  rw [ite_eq_right zero, ite_eq_left kind] at read
  by_cases bad : last = 0 ∨ scanned.writes ≠ emptyStateSet
  · rw [ite_eq_left bad] at read
    contradiction
  rw [ite_eq_right bad] at read
  have same : returned = result := (Option.some.inj read).symm
  have readMask : returned.reads = result.reads := congrArg ApplicationScan.reads same
  have writeMask : returned.writes = result.writes := congrArg ApplicationScan.writes same
  change scanned.scan.position ≠ 0 ∧ last ≠ 0 ∧ returned.reads = result.reads ∧ returned.writes = result.writes ∧
      scanned.writes = emptyStateSet
  exact ⟨zero, fun failed => bad (.inl failed), readMask, writeMask, Classical.not_not.mp fun written => bad (.inr written)⟩

theorem result_at {file : OriginalFile} {h s static} {env : Statements.Environment} {scanned code returned arm globals}
    (block : BlockAt file h s static env scanned code) (stored : env.functions.StoredReads h.signature.info)
    (capacity : h.signature.info.states.length ≤ maxStates)
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (bodyContext h s).arrayTypes) static)
    {c : OrdinaryCalls} (original : c.returned = ClosedPhysical.returned file) (tokens : c.primitives.takeToken = tokenAfter)
    (read : checkedReturn c file.prefixBytes h.catalog h (bodyContext h s) scanned = some returned)
    (ending : checkedEnding c file.prefixBytes globals h returned = some arm) (kind : h.item.kind = .function) :
    ∃ value, ResultAt file h s static env scanned code arm value := by
  let raw := c.returned file.prefixBytes (bodyContext h s) scanned.scan (mark h) h.catalog
  obtain ⟨_, semicolon, readMask, writeMask, empty⟩ := function_return read kind
  change c.primitives.takeToken file.prefixBytes raw.after (.symbol ";") ≠ 0 at semicolon
  rw [tokens] at semicolon
  have positive : raw.after ≠ 0 := Expressions.model_fixed_input_nonzero _ _ ";" false semicolon
  have actual : raw = ClosedPhysical.returned file file.prefixBytes (bodyContext h s) scanned.scan (mark h) h.catalog := by
    dsimp only [raw]
    rw [original]
  obtain ⟨value, source, projected⟩ := ClosedPhysical.returned_original same scanned.scan (mark h) (actual ▸ positive)
  have effect : raw = NativeInput.parsedResult ⟨bodyContext h s, h.catalog, none⟩ value := actual.trans projected
  obtain ⟨_, _, installed⟩ := checkedEnding_source ending
  have returnedReads : arm.reads = stateUnion scanned.reads raw.reads.stateReads := (congrArg ArmResult.reads installed).trans readMask
  have stores : arm.writes = emptyStateSet := (congrArg ArmResult.writes installed).trans (writeMask.trans empty)
  refine ⟨value, ⟨⟨block.source, source, block.started, block.bounded, block.compatible, block.path⟩, ?_, stores⟩⟩
  have privateRole : h.catalog.role = .packageRoutine ∨ h.catalog.role = .protectedAction := by
    cases inside : h.inAction <;> simp [PackageHeader.catalog, inside]
  have covered := ReadEffects.complete_covered (⟨bodyContext h s, h.catalog, none⟩ : ReadEffects.Context) (Or.inr privateRole)
    capacity file.prefixBytes.length env.functions.reads (stored.covered (ctx := ⟨bodyContext h s, h.catalog, none⟩))
    value.value.term value.value.nested
  intro cell used
  rw [returnedReads, effect]
  exact union_right (info := h.signature.info) capacity scanned.reads _ cell (covered cell used)

/-- A successful return advances the cursor and unions the result reads for a
function. Procedures pass the reached scan through to the closing name. -/
theorem ending_includes {c : OrdinaryCalls} {text globals h catalog ctx scanned returned arm}
    (capacity : h.signature.info.states.length ≤ maxStates)
    (read : checkedReturn c text catalog h ctx scanned = some returned)
    (ending : checkedEnding c text globals h returned = some arm) :
    scanned.scan.position ≠ 0 ∧ Included (scanEffects h.signature.info scanned) (maskEffects h.signature.info arm.reads arm.writes) := by
  obtain ⟨_, _, result⟩ := checkedEnding_source ending
  have reads : arm.reads = returned.reads := congrArg ArmResult.reads result
  have writes : arm.writes = returned.writes := congrArg ArmResult.writes result
  rw [reads, writes]
  by_cases kind : h.item.kind = .function
  · obtain ⟨present, _, accumulated, kept, _⟩ := function_return read kind
    rw [accumulated, kept]
    exact ⟨present, mask_included (info := h.signature.info) (union_left capacity _ _) (fun _ found => found)⟩
  · by_cases zero : scanned.scan.position = 0
    · simp only [checkedReturn, zero, ite_true, reduceCtorEq] at read
    · have same : scanned = returned := Option.some.inj (by simpa only [checkedReturn, zero, kind, ite_false] using read)
      subst returned
      exact ⟨zero, Included.refl _⟩

end ReturnReading

/-- The shared metadata update selects precisely the row whose masks and
assigned flag were returned by the ordinary footer. -/
theorem installed_effects {globals : ParserState} (h : PackageHeader) (arm : ArmResult)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := arm.install h globals
    (out.info.routineAt out.info.completed).effects out.info = maskEffects h.signature.info arm.reads arm.writes := by
  dsimp only
  rw [arm.installed_routine h globals room]
  rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
