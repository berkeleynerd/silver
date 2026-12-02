module

public import Silver.ScalarBasicStatementComposition
public import Silver.ScalarControlLeafAgreement

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages

theorem RowAt.read {s read id after first last before ordinal r}
    (source : RowAt s read id after first last before ordinal r) :
    s.entry read id after first last before ordinal = some r := by
  have selection := source.selected
  rw [source.cursor, source.written, source.named] at selection
  have next := source.punctuation
  rw [source.written] at next
  simp only [Site.entry, ← selection, source.nonzero, source.empty, false_or, ne_eq,
    not_true_eq_false, ite_false, ← source.payload, source.present, ← next, source.nextPresent]
  rw [← source.written, ← source.cursor, ← source.named]


theorem RowsAt.read {s read id after first last before order entries finish}
    (source : RowsAt s read id after first last before order entries finish) :
    s.parseRows read id after first last before order = some finish := by
  induction source with
  | done => rfl
  | next row _ ih => simp only [Site.parseRows, row.read]; exact ih

theorem CallAt.entered {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) : c.opening = some start := by
  cases source.opening with
  | bare zero noOpening =>
    simp [Invocation.opening, source.readsInRange, source.writesInRange, zero, noOpening]
  | actuals count first within slots present =>
    have nonzero := Nat.ne_of_gt first
    simp [Invocation.opening, source.readsInRange, source.writesInRange, count, nonzero,
      Nat.not_lt.mpr within, Nat.not_lt.mpr slots, present]

/-- The callee and the syntax-bearing formal rows come from the same original
head, opening and ordered argument traversal used by the native call. -/
noncomputable def readPayload {file} (sources : Sources file) (site : Site) : Option (Identity × ProcedureCall.Payload) := do
  let (id, after) ← resolver.eval site.text site.ctx site.catalog site.locals site.before.scan.position
  let c : Invocation := ⟨site, id, after⟩
  let start ← c.opening
  let parsed ← site.parseRows (originalRead sources) id after c.item.formalFirst c.lastSlot start c.slots
  return (id, c.payload sources parsed.rows)

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
open Compose Predicate PackageBindings ApplicationPackages ProcedureCallNative

theorem Original.payload_read {file} {s : Sources file} {site id payload after}
    (source : Original s site id payload after) : readPayload s site = some (id, payload) := by
  cases source with
  | @statement c out t =>
    obtain ⟨site, id, last⟩ := c
    have head := (resolve_iff t.originBound).mpr t.header
    simp only [readPayload, head, bind, Option.bind_some, t.call.entered, t.call.traversal.read]
    rfl

theorem Original.unique {file} {s : Sources file} {site id payload after other second finish}
    (a : Original s site id payload after) (b : Original s site other second finish) :
    id = other ∧ payload = second := by
  have same := Option.some.inj (a.payload_read.symm.trans b.payload_read)
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
