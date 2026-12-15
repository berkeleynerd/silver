module

public import Silver.ProtectedApplicationMaskEquations
public import Silver.ScalarControlApplicationMaskTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ControlBlocks ProtectedObjects

/-- The full source traversal retains each native mask boundary. Protected
leaves carry their actual source readings and exact mask equations; ordinary
leaves keep the existing source certificates unchanged. -/
inductive FullMaskTrace (file : OriginalFile) : ParseContext → Visibility.Catalog → Bodies →
    (ParseContext → ConditionGrammar file.prefixBytes) → Masks → Block → Masks → Prop
  | empty {ctx catalog bodies lengths initial} : FullMaskTrace file ctx catalog bodies lengths initial .empty initial
  | basic {ctx catalog bodies before next final item rest} {lengths : ParseContext → ConditionGrammar file.prefixBytes}
      (source : Statements.StepAt file ctx catalog bodies (lengths ctx) before item next)
      (readers : Statements.ReaderFacts file ctx catalog bodies (lengths ctx))
      (tail : FullMaskTrace file ctx catalog bodies lengths (masks next) rest final) :
      FullMaskTrace file ctx catalog bodies lengths (masks before) (.basic item rest) final
  | procedure {s : ProcedureCallNative.Sources file} {ctx catalog locals before id payload next final rest}
      (source : ProcedureCall.Original s ⟨file.text, ctx, catalog, locals, before⟩ id payload next)
      (context : ProcedureCallNative.Context s ⟨file.text, ctx, catalog, locals, before⟩)
      (tail : FullMaskTrace file ctx catalog (s.bodies catalog) (s.lengths []) (masks next) rest final) :
      FullMaskTrace file ctx catalog (s.bodies catalog) (s.lengths []) (masks before)
        (.procedure (ProcedureCall.originalStatement ⟨file.text, ctx, catalog, locals, before⟩ payload id) rest) final
  | getter {site : BasicStatement.Site file} {call rest final}
      (source : ApplicationBasic.GetterReading site call)
      (tail : FullMaskTrace file site.ctx.model site.catalog (site.sources.bodies site.catalog) (site.sources.lengths [])
        (masks (ApplicationBasic.getterResult site)) rest final) :
      FullMaskTrace file site.ctx.model site.catalog (site.sources.bodies site.catalog) (site.sources.lengths [])
        (masks site.before) (.basic (ApplicationBasic.getterStatement site call) rest) final
  | acquiring {site : BasicStatement.Site file} {layout id after trace rest final}
      (source : ApplicationBasic.ProcedureReading site layout id after trace)
      (tail : FullMaskTrace file site.ctx.model site.catalog (site.sources.bodies site.catalog) (site.sources.lengths [])
        (masks (ApplicationBasic.procedureResult site id after)) rest final) :
      FullMaskTrace file site.ctx.model site.catalog (site.sources.bodies site.catalog) (site.sources.lengths [])
        (masks site.before) (.procedure (ApplicationBasic.procedureStatement site id after trace) rest) final
  | conditional {ctx catalog bodies initial positive negative final yes no rest} {arm : Control.Arm}
      {lengths : ParseContext → ConditionGrammar file.prefixBytes}
      (guard : ∃ facts pos, ((reachedSource file ctx catalog ⟨0, 0⟩ ctx.flow bodies (lengths ctx)).condition
        .allElements).At facts pos arm.condition)
      (left : FullMaskTrace file ctx catalog bodies lengths (Masks.guard initial ctx catalog arm) yes positive)
      (right : FullMaskTrace file ctx catalog bodies lengths positive no negative)
      (tail : FullMaskTrace file ctx catalog bodies lengths negative rest final) :
      FullMaskTrace file ctx catalog bodies lengths initial (.conditional arm yes no rest) final
  | iteration {s : Loop.Site file} {r header middle final body rest} {lengths : ParseContext → ConditionGrammar file.prefixBytes}
      (source : Loop.Checks s header r)
      (selected : Loop.Selected s header r)
      (atSite : s.lengths = lengths s.ctx)
      (earlier : (s.catalog.role = .packageRoutine ∨ s.catalog.role = .protectedAction) →
        ∀ state ∈ s.catalog.library.states, s.binder.first ≠ state.name.first)
      (inside : FullMaskTrace file (s.inner r) s.catalog s.bodies lengths (masks (s.enter r)) body middle)
      (tail : FullMaskTrace file s.ctx s.catalog s.bodies lengths middle rest final) :
      FullMaskTrace file s.ctx s.catalog s.bodies lengths (masks s.before)
        (.iteration (s.inner r) (s.ctx.scalarNames.length + 1) header body rest) final

theorem FullMaskTrace.ofOrdinary {file ctx catalog bodies lengths initial code final}
    (source : MaskTrace file ctx catalog bodies lengths initial code final) :
    FullMaskTrace file ctx catalog bodies lengths initial code final := by
  induction source with
  | empty => exact .empty
  | basic source readers _ tail => exact .basic source readers tail
  | procedure source context _ tail => exact .procedure source context tail
  | conditional source _ _ _ left right tail => exact .conditional source left right tail
  | iteration source selected atSite earlier _ _ inside tail =>
    exact .iteration source selected atSite earlier inside tail

theorem FullMaskTrace.append {file ctx catalog bodies lengths initial middle final one two}
    (a : FullMaskTrace file ctx catalog bodies lengths initial one middle)
    (b : FullMaskTrace file ctx catalog bodies lengths middle two final) :
    FullMaskTrace file ctx catalog bodies lengths initial (one.append two) final := by
  induction a with
  | empty => exact b
  | basic source readers _ ih => exact .basic source readers (ih b)
  | procedure source context _ ih => exact .procedure source context (ih b)
  | getter source _ ih => exact .getter source (ih b)
  | acquiring source _ ih => exact .acquiring source (ih b)
  | conditional guard left right _ _ _ ih => exact .conditional guard left right (ih b)
  | iteration source selected atSite earlier inside _ _ ih =>
    exact .iteration source selected atSite earlier inside (ih b)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
