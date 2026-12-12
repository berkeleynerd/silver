module

public import Silver.ProtectedApplicationBasicComposition
public import Silver.ScalarControlApplicationFullSourceTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ControlBlocks
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

/-- Semantic composition, lexical traits and the native mask traversal
belong to this particular full source block. -/
structure FullSourceBlock {file} (p : OriginalBody file) (scope : Scope) (flag : Bool)
    (before after : ApplicationScan) (code : Block) : Prop where
  source : Full.Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout
    (p.sources.lengths [] scope.ctx) before code after
  traits : p.Traits scope flag code
  masks : FullMaskTrace file scope.ctx scope.catalog (p.sources.bodies scope.catalog)
    (p.sources.lengths []) (Application.masks before) code (Application.masks after)
  sites : ProtectedObjects.Locking.Sites file scope.catalog before.acquiresProtected code after.acquiresProtected

theorem FullSourceBlock.empty {file} (p : OriginalBody file) (scope : Scope) (flag : Bool)
    (before : ApplicationScan) : FullSourceBlock p scope flag before before .empty :=
  ⟨.empty, p.empty_traits .., .empty, .empty⟩

theorem FullSourceBlock.append {file p scope flag before middle after head rest}
    (one : FullSourceBlock (file := file) p scope flag before middle head)
    (two : FullSourceBlock p scope flag middle after rest) :
    FullSourceBlock p scope flag before after (head.append rest) :=
  ⟨one.source.append two.source, p.append_traits one.traits two.traits, one.masks.append two.masks,
    one.sites.append two.sites⟩

theorem full_source_basic {file p scope before}
    (entry : OriginalBody.Entry (file := file) p scope before) (valid : file.Valid)
    (completed : scope.catalog.library.completed ≤ scope.catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup scope.catalog scope.ctx.arrayTypes)
      (p.sources.bodies scope.catalog))
    (selected : select scope before = .basic)
    (accepted : (ProtectedObjects.ApplicationBasic.read (p.site scope before)).scan.position ≠ 0) :
    ∃ code, SourceTree.Trace (fullSourceStep p) (.statement scope before) code ∧
      FullSourceBlock p scope before.allowProcedureCalls before
        (ProtectedObjects.ApplicationBasic.read (p.site scope before)) code := by
  obtain ⟨code, decoded, composed, traits, masks, sites⟩ := full_basic_composition entry valid completed declarations accepted
  refine ⟨code, SourceTree.Trace.leaf ?_, composed, traits, masks, sites⟩
  change fullSourceStatement p scope before = _
  rw [fullSourceStatement, selected, decoded]
  rfl

def fullArmEffects (s : ApplicationScan) := (armEffects s, s.acquiresProtected)

theorem full_source_choice {file p scope state item guard rest}
    (frame : GuardFrames (file := file) p scope state item guard)
    {yesCode noCode}
    (yes : FullSourceBlock p scope state.value.allowProcedureCalls (positiveScan p scope state) item.branch yesCode)
    {start finish : ApplicationScan} (negative : start.scan.facts = item.whenFalse)
    (other : fullArmEffects start = fullArmEffects item.branch)
    (no : FullSourceBlock p scope state.value.allowProcedureCalls start finish noCode)
    (last : finish.scan.facts = rest)
    {before after : ApplicationScan} (begins : state.value.scan.facts = before.scan.facts)
    (ends : after.scan.facts = item.branch.scan.facts.join rest)
    (first : fullArmEffects before = fullArmEffects state.value) (lastEffects : fullArmEffects after = fullArmEffects finish) :
    FullSourceBlock p scope state.value.allowProcedureCalls before after (.conditional guard yesCode noCode .empty) := by
  have initial : armEffects before = armEffects state.value := congrArg Prod.fst first
  have final : armEffects after = armEffects finish := congrArg Prod.fst lastEffects
  have otherMasks : armEffects start = armEffects item.branch := congrArg Prod.fst other
  have yesSource := yes.source
  rw [← frame.positive] at yesSource
  have hazard : guard.thenInput.scan.outputOnInvalid = state.value.scan.outputOnInvalid := by
    rw [frame.source.input]
    rfl
  refine ⟨.conditional frame.source begins yesSource no.source (negative.trans frame.negative) ?_
    ⟨hazard.trans (congrArg Prod.snd initial).symm, congrArg Prod.snd otherMasks, congrArg Prod.snd final⟩ .empty,
    p.choice_traits guard yes.traits no.traits, ?_, ?_⟩
  · rw [ends, ← last, ParseContext.flow_join]
  · have guarded : masks (positiveScan p scope state) = (masks before).guard scope.ctx scope.catalog guard := by
      calc
        _ = masks (Control.thenInput file.prefixBytes scope.ctx scope.catalog state.value guard.condition) :=
          congrArg masks (frame.positive.symm.trans frame.source.input)
        _ = (masks state.value).guard scope.ctx scope.catalog guard := by
          simp only [masks, Masks.guard, Control.thenInput, ApplicationScan.withReadEffect,
            ApplicationScan.readEffect, ScalarReadEffects.unionReads]
        _ = _ := congrArg (fun m : Masks => m.guard scope.ctx scope.catalog guard) (congrArg Prod.fst initial).symm
    have positive := yes.masks
    have alternative := no.masks
    rw [guarded] at positive
    rw [show masks start = masks item.branch from congrArg Prod.fst otherMasks] at alternative
    rw [show masks after = masks finish from congrArg Prod.fst final]
    exact .conditional ⟨_, _, frame.parsed⟩ positive alternative .empty
  · have entered : (positiveScan p scope state).acquiresProtected = state.value.acquiresProtected := by
      simp only [positiveScan, Guard.branch, ApplicationScan.withReadEffect]
    have yesSites := yes.sites
    have noSites := no.sites
    rw [entered] at yesSites
    rw [show start.acquiresProtected = item.branch.acquiresProtected from congrArg Prod.snd other] at noSites
    rw [show before.acquiresProtected = state.value.acquiresProtected from congrArg Prod.snd first,
      show after.acquiresProtected = finish.acquiresProtected from congrArg Prod.snd lastEffects]
    exact yesSites.conditional noSites

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
open Predicate Packages ApplicationPackages ControlBlocks

/-- The existing loop header and native entry/exit equations compose a full
body without imposing ordinary-source invariants on its protected leaves. -/
theorem Source.full_composed {file : OriginalFile} {scanner s calls r after layout header}
    (found : Source (file := file) scanner s calls r after) (checked : Checks s header r)
    (declared : s.ctx.declarationCount ≤ s.ctx.scalarNames.length)
    (space : s.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit)
    (bodyMode : s.ctx.elaborating = false) (ready : ScalarExpression.BodyReady s.ctx.scalarNames)
    (count : s.before.scan.facts.count = s.ctx.scalarNames.length)
    {innerLengths : ConditionGrammar file.prefixBytes} {code : Block}
    (readers : Statements.ReaderFacts file (s.inner r) s.catalog s.bodies innerLengths)
    (child : Full.Composition file (s.inner r) s.catalog s.bodies layout innerLengths
      (s.enter r) code (calls.run s r)) :
    Full.Composition file s.ctx s.catalog s.bodies layout s.lengths s.before
      (.iteration (s.inner r) (s.ctx.scalarNames.length + 1) header code .empty) after := by
  have analysis := inner_analysis s r declared space
  rw [checked.bounds] at analysis
  refine .iteration checked.operands checked.checked analysis rfl readers
    (checked.entry_flow bodyMode ready count space) child ?_ ?_ .empty
  · rw [found.exit_fields.1]
    exact checked.exit_flow _ bodyMode ready count
  · have entered := congrArg (fun a : ApplicationScan => a.scan.outputOnInvalid) checked.input
    exact ⟨entered, found.ended ▸ rfl⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
