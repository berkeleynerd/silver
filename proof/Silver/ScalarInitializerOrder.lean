module

public import Silver.ScalarInitializerDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer ArrayBindings.InitializerCells

/-- Source layouts allocate the semantic cells of a new array outside the
already visible objects and symbolic formals. -/
def Target.FreshArray (facts : Facts) : Target → Prop
  | .integerArray item => ∀ i, item.descriptor.ContainsCell i → facts.captured i = none
  | .booleanArray item => ∀ i, item.booleanDescriptor.ContainsCell i → facts.booleans.initialized i = false
  | _ => True

/-- As declarations are appended, earlier visible objects retain both their
captured facts and their actual stored values. This includes array components
and String bounds, not just the scalar variables. -/
structure Extends (before : Facts) (old : Stores) (after : Facts) (new : Stores) : Prop where
  integers : ∀ i b, before.captured i = some b → after.captured i = some b ∧ new.frame.integers i = old.frame.integers i
  booleans : ∀ i, before.booleans.initialized i = true →
    after.booleans.initialized i = true ∧ new.frame.booleans i = old.frame.booleans i
  texts : ∀ i cell, before.texts i = some cell → after.texts i = some cell ∧ new.texts i = old.texts i

theorem Extends.refl (facts : Facts) (s : Stores) : Extends facts s facts s :=
  ⟨fun _ _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩, fun _ _ h => ⟨h, rfl⟩⟩

theorem Extends.trans {a b c : Facts} {s t u : Stores} (first : Extends a s b t) (later : Extends b t c u) :
    Extends a s c u := by
  constructor
  · intro i bounds h
    obtain ⟨present, same⟩ := first.integers i bounds h
    obtain ⟨last, eq⟩ := later.integers i bounds present
    exact ⟨last, eq.trans same⟩
  · intro i h
    obtain ⟨present, same⟩ := first.booleans i h
    obtain ⟨last, eq⟩ := later.booleans i present
    exact ⟨last, eq.trans same⟩
  · intro i cell h
    obtain ⟨present, same⟩ := first.texts i cell h
    obtain ⟨last, eq⟩ := later.texts i cell present
    exact ⟨last, eq.trans same⟩

theorem Target.extends (before : Facts) (stores : Stores) (caller : Caller) (t : Target)
    (rhs : t.Operand) (a : t.Abstract) (v : t.Concrete) {input : Source}
    (placed : t.Placed before rhs) (fresh : t.FreshArray before) (value : t.Matches input a v) :
    Extends before stores (t.installFacts before caller rhs a) (t.installStores stores v) := by
  cases t with
  | integer i m d =>
    refine ⟨?_, fun _ h => ⟨h, rfl⟩, fun _ _ h => ⟨h, rfl⟩⟩
    intro j b h
    have distinct : j ≠ i := by rintro rfl; rw [placed.1] at h; cases h
    simpa only [installFacts, installStores, put, distinct, ↓reduceIte] using And.intro h (rfl : stores.frame.integers j = _)
  | boolean i m =>
    refine ⟨fun _ _ h => ⟨h, rfl⟩, ?_, fun _ _ h => ⟨h, rfl⟩⟩
    intro j h
    have distinct : j ≠ i := by rintro rfl; rw [placed] at h; cases h
    exact ⟨Boolean.Analysis.initialize_preserves _ _ _ _ h, Boolean.put_other _ _ _ _ distinct⟩
  | integerArray item =>
    refine ⟨?_, fun _ h => ⟨h, rfl⟩, fun _ _ h => ⟨h, rfl⟩⟩
    intro j b h
    have outside : ¬item.descriptor.ContainsCell j := by intro inside; rw [fresh j inside] at h; cases h
    have n := value.1
    have m := value.2.length.trans n
    have apart : ¬(item.descriptor.base ≤ j ∧ j - item.descriptor.base < a.length) := by
      simp only [ArrayDescriptor.ContainsCell] at outside; omega
    have apart' : ¬(item.descriptor.base ≤ j ∧ j - item.descriptor.base < v.length) := by
      simp only [ArrayDescriptor.ContainsCell] at outside; omega
    simpa only [installFacts, installStores, installRanges, ArrayDescriptor.initializeValues, apart, apart', ↓reduceIte]
      using And.intro h (rfl : stores.frame.integers j = _)
  | booleanArray item =>
    refine ⟨fun _ _ h => ⟨h, rfl⟩, ?_, fun _ _ h => ⟨h, rfl⟩⟩
    intro j h
    have outside : ¬item.booleanDescriptor.ContainsCell j := by
      intro inside
      rw [fresh j inside] at h
      cases h
    have len := placed.2.2.2.2.1
    have n : v.length = item.booleanDescriptor.length := value.trans len
    have apart : ¬(item.booleanDescriptor.base ≤ j ∧ j - item.booleanDescriptor.base < v.length) := by
      change ¬(item.booleanDescriptor.base ≤ j ∧ j < item.booleanDescriptor.base + item.booleanDescriptor.length) at outside
      omega
    simpa only [installFacts, installStores, Boolean.ArrayDescriptor.initializeAnalysis, outside, ↓reduceIte,
      Boolean.ArrayDescriptor.initializeValues, apart] using And.intro h (rfl : stores.frame.booleans j = _)
  | text i cell =>
    refine ⟨fun _ _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩, ?_⟩
    intro j c h
    have distinct : j ≠ i := by rintro rfl; rw [placed] at h; cases h
    simpa only [installFacts, installStores, Bindings.put, distinct, ↓reduceIte] using And.intro h (rfl : stores.texts j = _)
  | metadata => exact Extends.refl _ _

structure Declaration where
  site : Site
  scope : Scope
  target : Target
  rhs : target.Operand

def Declaration.admit (d : Declaration) (ctx : EntryContext) (before : Facts) : Option d.target.Abstract :=
  let caller := d.scope.caller ctx before
  d.target.check before caller (d.scope.checker ctx caller) (d.scope.flow ctx before) d.rhs

def Declaration.next (d : Declaration) (ctx : EntryContext) (before : Facts) (a : d.target.Abstract) : Facts :=
  d.target.installFacts before (d.scope.caller ctx before) d.rhs a

def Declaration.read (d : Declaration) (args : Inputs) (stores : Stores) : Option d.target.Concrete :=
  d.target.evaluate stores (d.scope.evaluator args.globals) (d.scope.state args stores) d.rhs

def checkDeclarations (ctx : EntryContext) : Facts → List Declaration → Option Facts
  | before, [] => some before
  | before, d :: rest => (d.admit ctx before).bind fun a => checkDeclarations ctx (d.next ctx before a) rest

/-- Runtime range and length checks are explicit at the declaration boundary,
after computing the RHS and before installing any new object or cell. -/
def Target.conforms (input : Source) : (t : Target) → t.Concrete → Bool
  | .integer _ _ domain, value => (ScalarType.integer domain).contains (.integer value)
  | .integerArray item, values =>
    decide (values.length = item.descriptor.length) && values.all (fun v => decide (item.componentBounds.Contains v))
  | .booleanArray item, values => decide (values.length = item.length)
  | .text _ cell, value => match cell.domain with
    | .fixed bounds => decide (value.bounds = bounds ∧ value.bytes.length = bounds.length)
    | .argument => decide (value.bytes.length = input.length)
  | _, _ => true

theorem Target.conforms_of_match (input : Source) (t : Target) (a : t.Abstract) (v : t.Concrete)
    (concrete : t.Matches input a v) : t.conforms input v = true := by
  cases t with
  | integer i m d => exact (ScalarType.contains_iff ..).mpr (show d.Contains v from
      ⟨Int.le_trans concrete.1.2.1 concrete.2.1, Int.le_trans concrete.2.2 concrete.1.2.2⟩)
  | integerArray item =>
    change List Interval at a
    change List Int at v
    obtain ⟨width, segment⟩ := concrete
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (segment.length.trans width), List.all_eq_true.mpr ?_⟩
    intro value member
    obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp member
    have atPair : i < a.length := segment.length ▸ inside
    obtain ⟨cell, fit⟩ := segment.fits i atPair
    have actual : a[i].Contains v[i] := by simpa [List.getD_eq_getElem?_getD, inside] using fit
    exact decide_eq_true ⟨Int.le_trans cell.2.1 actual.1, Int.le_trans actual.2 cell.2.2⟩
  | booleanArray _ => exact decide_eq_true concrete
  | text i cell =>
    change TextValue at v
    obtain ⟨valid, matchesDomain⟩ := concrete
    cases domain : cell.domain with
    | fixed bounds =>
      simp only [domain] at matchesDomain
      exact (by simpa only [conforms, domain, decide_eq_true_eq] using
        And.intro matchesDomain (valid.length.trans (congrArg StringObjectBounds.Bounds.length matchesDomain)))
    | argument =>
      simp only [domain] at matchesDomain
      simpa only [conforms, domain, decide_eq_true_eq] using matchesDomain
  | boolean | metadata => rfl

def executeDeclarations (args : Inputs) : Stores → List Declaration → Option Stores
  | before, [] => some before
  | before, d :: rest => (d.read args before).bind fun v =>
    if d.target.conforms args.input v then executeDeclarations args (d.target.installStores before v) rest else none

/-- Every RHS sees its own resolution layout and earlier callable prefix.
Source correspondence must supply these occurrence and ordering facts. -/
structure Declaration.Form (d : Declaration) (ctx : EntryContext) (before : Facts) : Prop where
  ready : d.scope.Ready ctx (d.scope.caller ctx before)
  readable : d.target.readable (d.scope.caller ctx before) d.rhs
  placed : d.target.Placed before d.rhs
  fresh : d.target.FreshArray before
  occurrences : ∀ e ∈ d.scope.entries, e.key.site.Nested d.site

def Formed (ctx : EntryContext) : Facts → List Declaration → Prop
  | _, [] => True
  | before, d :: rest =>
      d.Form ctx before ∧ (∀ other ∈ rest, d.site.unit = other.site.unit ∧ d.site.span.after ≤ other.site.span.first) ∧
      ∀ a, d.admit ctx before = some a → Formed ctx (d.next ctx before a) rest

/-- This trace retains the actual result at every declaration. The concrete
evaluation and the abstract admission of each raw operand use the same row. -/
inductive Trace (ctx : EntryContext) (args : Inputs) : Facts → Stores → List Declaration → Facts → Stores → Prop
  | done (facts stores) : Trace ctx args facts stores [] facts stores
  | step {before stores d rest final out} {a : d.target.Abstract} {v : d.target.Concrete} :
      d.admit ctx before = some a → d.read args stores = some v → d.target.Matches args.input a v →
      (d.next ctx before a).Fits args (d.target.installStores stores v) →
      Trace ctx args (d.next ctx before a) (d.target.installStores stores v) rest final out →
      Trace ctx args before stores (d :: rest) final out

theorem ordered_execution {ctx : EntryContext} {args : Inputs} (entry : args.Fits ctx)
    {before final : Facts} {stores : Stores} {items : List Declaration}
    (formed : Formed ctx before items) (checked : checkDeclarations ctx before items = some final)
    (fitting : before.Fits args stores) :
    ∃ out, executeDeclarations args stores items = some out ∧ final.Fits args out ∧
      Extends before stores final out ∧ Trace ctx args before stores items final out := by
  induction items generalizing before stores with
  | nil =>
    cases Option.some.inj checked
    exact ⟨stores, rfl, fitting, .refl _ _, .done _ _⟩
  | cons d rest ih =>
    obtain ⟨form, _, tailForm⟩ := formed
    obtain ⟨a, admitted, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨v, read, matched⟩ := d.target.sound d.scope fitting entry form.ready d.rhs a form.placed form.readable admitted
    have next := d.target.install_fits fitting (d.scope.caller ctx before) d.rhs a v form.placed matched
    obtain ⟨out, done, finalFit, keep, trace⟩ := ih (tailForm a admitted) tail next
    have previous := d.target.extends before stores (d.scope.caller ctx before) d.rhs a v form.placed form.fresh matched
    exact ⟨out, by simp only [executeDeclarations, show d.read args stores = some v from read, Option.bind_some,
      d.target.conforms_of_match _ _ _ matched, ↓reduceIte, done],
      finalFit, previous.trans keep, .step admitted read matched next trace⟩

end Silver.ScalarFunctions.Initializers
