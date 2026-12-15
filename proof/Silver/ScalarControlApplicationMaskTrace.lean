module

public import Silver.ScalarControlPackageLoop

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ApplicationPackageFrameLayout ControlBlocks
open Ordinary (OriginalBody Scope)

structure Masks where
  reads : PackageBindings.StateSet
  writes : PackageBindings.StateSet
  directCallees : PackageBindings.RoutineSet

def masks (scan : ApplicationScan) : Masks := ⟨scan.reads, scan.writes, scan.directCallees⟩

def Masks.guard (initial : Masks) (ctx : ParseContext) (catalog : Visibility.Catalog) (arm : Control.Arm) : Masks :=
  {initial with
    reads := PackageBindings.stateUnion initial.reads (Control.effects ctx catalog arm.condition).stateReads
    directCallees := PackageBindings.unionCallees initial.directCallees (Control.effects ctx catalog arm.condition).directCallees}

/-- The source checker visits both arms in order and accumulates effects
from each. This trace retains exact native masks at every boundary, including
the incoming masks on a required or optional body. -/
inductive MaskTrace (file : OriginalFile) : ParseContext → Visibility.Catalog → Bodies → (ParseContext → ConditionGrammar file.prefixBytes) →
    Masks → Block → Masks → Prop
  | empty {ctx catalog bodies lengths initial} : MaskTrace file ctx catalog bodies lengths initial .empty initial
  | basic {ctx catalog bodies before next final item rest} {lengths : ParseContext → ConditionGrammar file.prefixBytes}
      (source : Statements.StepAt file ctx catalog bodies (lengths ctx) before item next)
      (readers : Statements.ReaderFacts file ctx catalog bodies (lengths ctx))
      (tail : MaskTrace file ctx catalog bodies lengths (masks next) rest final) :
      MaskTrace file ctx catalog bodies lengths (masks before) (.basic item rest) final
  | procedure {s : ProcedureCallNative.Sources file} {ctx catalog locals before id payload next final rest}
      (source : ProcedureCall.Original s ⟨file.text, ctx, catalog, locals, before⟩ id payload next)
      (context : ProcedureCallNative.Context s ⟨file.text, ctx, catalog, locals, before⟩)
      (tail : MaskTrace file ctx catalog (s.bodies catalog) (s.lengths []) (masks next) rest final) :
      MaskTrace file ctx catalog (s.bodies catalog) (s.lengths []) (masks before)
        (.procedure (ProcedureCall.originalStatement ⟨file.text, ctx, catalog, locals, before⟩ payload id) rest) final
  | conditional {ctx catalog bodies initial positive negative final yes no rest} {arm : Control.Arm}
      {lengths : ParseContext → ConditionGrammar file.prefixBytes}
      (guard : ∃ facts pos, ((reachedSource file ctx catalog ⟨0, 0⟩ ctx.flow bodies (lengths ctx)).condition
        .allElements).At facts pos arm.condition)
      (left : MaskTrace file ctx catalog bodies lengths (Masks.guard initial ctx catalog arm) yes positive)
      (right : MaskTrace file ctx catalog bodies lengths positive no negative)
      (tail : MaskTrace file ctx catalog bodies lengths negative rest final) :
      MaskTrace file ctx catalog bodies lengths initial (.conditional arm yes no rest) final
  | iteration {s : Loop.Site file} {r header middle final body rest} {lengths : ParseContext → ConditionGrammar file.prefixBytes}
      (source : Loop.Checks s header r)
      (selected : Loop.Selected s header r)
      (atSite : s.lengths = lengths s.ctx)
      (earlier : (s.catalog.role = .packageRoutine ∨ s.catalog.role = .protectedAction) →
        ∀ state ∈ s.catalog.library.states, s.binder.first ≠ state.name.first)
      (inside : MaskTrace file (s.inner r) s.catalog s.bodies lengths (masks (s.enter r)) body middle)
      (tail : MaskTrace file s.ctx s.catalog s.bodies lengths middle rest final) :
      MaskTrace file s.ctx s.catalog s.bodies lengths (masks s.before)
        (.iteration (s.inner r) (s.ctx.scalarNames.length + 1) header body rest) final

theorem MaskTrace.append {file ctx catalog bodies lengths initial middle final one two}
    (a : MaskTrace file ctx catalog bodies lengths initial one middle)
    (b : MaskTrace file ctx catalog bodies lengths middle two final) :
    MaskTrace file ctx catalog bodies lengths initial (one.append two) final := by
  induction a with
  | empty => exact b
  | basic source readers _ ih => exact .basic source readers (ih b)
  | procedure source context _ ih => exact .procedure source context (ih b)
  | conditional guard left right _ _ _ ih => exact .conditional guard left right (ih b)
  | iteration source selected atSite earlier inside _ _ ih => exact .iteration source selected atSite earlier inside (ih b)

structure TracedReading {file} (p : OriginalBody file) (scope : Scope) (flag : Bool) (before after : ApplicationScan) : Prop where
  decoded : ∃ code, Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout
    (p.sources.lengths [] scope.ctx) before code after ∧ p.Traits scope flag code ∧
    MaskTrace file scope.ctx scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths [])
      (masks before) code (masks after)

theorem TracedReading.reading {file p scope flag before after} (trace : TracedReading (file := file) p scope flag before after) :
    p.Reading scope flag before after := by
  obtain ⟨code, source, traits, _⟩ := trace.decoded
  exact ⟨code, source, traits⟩

theorem TracedReading.append {file p scope flag initial middle final}
    (one : TracedReading (file := file) p scope flag initial middle) (two : TracedReading p scope flag middle final) :
    TracedReading p scope flag initial final := by
  obtain ⟨a, first, traits, traced⟩ := one.decoded
  obtain ⟨b, second, follows, rest⟩ := two.decoded
  exact ⟨a.append b, first.append second, p.append_traits traits follows, traced.append rest⟩

theorem TracedReading.empty {file} (p : OriginalBody file) (scope : Scope) (flag : Bool) (before : ApplicationScan) :
    TracedReading p scope flag before before := ⟨.empty, .empty, p.empty_traits .., .empty⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
