module

public import Silver.PeriodicSource
public import Silver.StaticTaskBoundWorker

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Inventory
open PackageBindings Reader
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools

attribute [local irreducible] Reader.capture Native.scan Reader.decimal

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {a : Inventory ctx sources}
  {w : Worker} {after : Nat}

/-- One-based producer position in the original body, both before and
after removing the preceding specification or the final pool padding. -/
structure OriginalByte (sources : ApplicationUnits.Bundle) (p : Nat) (ch : Char) : Prop where
  inside : (sources.units .packageBody).first ≤ p ∧ p < (sources.units .packageBody).after
  pool : sources.pool[p-1]? = some ch.toNat
  packed : (sources.pool.take sources.used)[p-1]? = some ch.toNat
  body : (sources.unitSource .packageBody)[p - (sources.units .packageBody).first]? = some ch.toNat

private theorem original_byte {p : Nat} {ch : Char} (valid : sources.Valid)
    (inside : (sources.units .packageBody).first ≤ p ∧ p < (sources.units .packageBody).after)
    (recorded : (sources.prefix .packageBody)[p-1]? = some ch.toNat) :
    OriginalByte sources p ch := by
  have bounds := sources.span_bounds valid .packageBody
  have pool := recorded
  rw [ApplicationUnits.Bundle.prefix, List.getElem?_take,
    ite_eq_left (show p - 1 < (sources.units .packageBody).after - 1 by omega)] at pool
  refine ⟨inside, pool, ?_, ?_⟩
  · rw [List.getElem?_take, ite_eq_left (show p - 1 < sources.used by omega)]
    exact pool
  · rw [sources.unitSource_eq_prefix_drop valid, List.getElem?_drop,
      show (sources.units .packageBody).first - 1 + (p - (sources.units .packageBody).first) = p - 1 by omega]
    exact recorded

/-- Each arithmetic check is strictly later than the preceding one,
between the original completion name and the protected call. -/
structure UnitSites (sources : ApplicationUnits.Bundle) (w : Worker) : Prop where
  ordered :
    w.completion.after ≤ w.timing.milliseconds ∧
    w.timing.milliseconds < w.timing.marginMinus ∧
    w.timing.marginMinus < w.timing.seconds ∧
    w.timing.seconds < w.timing.periodMinus ∧
    w.timing.periodMinus < w.timing.addition ∧
    w.timing.addition < w.objectName.first
  milliseconds : OriginalByte sources w.timing.milliseconds '.'
  marginMinus : OriginalByte sources w.timing.marginMinus '-'
  seconds : OriginalByte sources w.timing.seconds '.'
  periodMinus : OriginalByte sources w.timing.periodMinus '-'
  addition : OriginalByte sources w.timing.addition '+'

theorem PeriodicSource.unit_sites (source : a.PeriodicSource w after) : UnitSites sources w := by
  have bound := a.bound_worker w (by rw [source.rows]; simp)
  have left := bound.completion
  have right := bound.objectName
  rw [a.layout] at left right
  simp only [inUnit, decide_eq_true_eq] at left right
  obtain ⟨sites, _, timing, _, closing⟩ := source.captured
  have start := (WorkerSpans.keyword _ _ "is" sites.entered.1).2
  have ms := sites.entered.2
  have first := sites.ms.advances
  have threshold := sites.threshold
  have minus := sites.minus.advances
  have second := sites.seconds.advances
  have margin := sites.guard
  have subtract := sites.subtract.advances
  have plus := sites.plus.advances
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [timing]
  · omega
  · exact original_byte a.original.valid (by omega) sites.ms.found
  · exact original_byte a.original.valid (by omega) sites.minus.found
  · exact original_byte a.original.valid (by omega) sites.seconds.found
  · exact original_byte a.original.valid (by omega) sites.subtract.found
  · exact original_byte a.original.valid (by omega) sites.plus.found

theorem periodic_sites (a : Inventory ctx sources) (active : a.periodMS ≠ 0) :
    ∃ w after, a.PeriodicSource w after ∧ UnitSites sources w := by
  obtain ⟨w, after, source⟩ := a.periodic_source active
  exact ⟨w, after, source, source.unit_sites⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Inventory
