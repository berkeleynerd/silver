module

public import Silver.ScalarApplicationTailReading
public import Silver.ScalarControlScope

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ApplicationTail
open ApplicationPackages ApplicationPackageBodies Predicate ControlBlocks Packages

def fileFrame (file : OriginalFile) (context : ParseContext) (catalog : Visibility.Catalog)
    (procedures : ProcedureBindings.Metadata) : Frame := ⟨file.prefixBytes, context, catalog, procedures⟩

/-- Fold only the actual native statement scans, in order. The invariant can
carry cursor bounds, reader and frame readiness, and the initial call flag.
The append-closed property carries the scopes and call bindings of each block. -/
theorem reading_composition {file : OriginalFile} {ctx : ParseContext} {catalog : Visibility.Catalog} {procedures}
    {read : Reader} {stop required state scans out} {static : Bodies} {layout : FrameLayout}
    {lengths : ConditionGrammar file.prefixBytes} {valid : ApplicationScan → Prop} {property : Block → Prop}
    (reading : Reading (fileFrame file ctx catalog procedures) read stop required state scans out)
    (initial : valid state.value) (empty : property .empty)
    (append : ∀ {a b}, property a → property b → property (a.append b))
    (statement : ∀ before after : ApplicationScan, valid before → before.scan.position ≠ 0 →
      atBodyStop file.prefixBytes before.scan.position stop = false →
      read file.prefixBytes ctx before catalog procedures = after → before.scan.position < after.scan.position →
      ∃ piece, Composition file ctx catalog static layout lengths before piece after ∧ property piece ∧ valid after) :
    ∃ code, Composition file ctx catalog static layout lengths state.value code out ∧ property code ∧ valid out := by
  induction reading with
  | done current present stopped seen => exact ⟨.empty, .empty, empty, initial⟩
  | cons current next present active scanned advances later ih =>
    obtain ⟨piece, head, permitted, ready⟩ := statement current.value next initial present active scanned advances
    obtain ⟨rest, tail, allowed, finalReady⟩ := ih ready
    exact ⟨piece.append rest, head.append tail, append permitted allowed, finalReady⟩

/-- Construct a composed package Main or routine body from the returned tail
and the selected statement theorem. The native call fixes the incoming masks,
the catalogue, and every successor's masks and facts. The terminator remains
at the returned position. -/
theorem original_composition {file : OriginalFile} {ctx : ParseContext} {catalog : Visibility.Catalog} {procedures}
    {read : Reader} {input out : ApplicationScan} {stop required} {static : Bodies} {layout : FrameLayout}
    {lengths : ConditionGrammar file.prefixBytes} {valid : ApplicationScan → Prop} {property : Block → Prop}
    (run : (fileFrame file ctx catalog procedures).run read input stop required = out)
    (positive : out.scan.position ≠ 0) (initial : valid input) (empty : property .empty)
    (append : ∀ {a b}, property a → property b → property (a.append b))
    (statement : ∀ before after : ApplicationScan, valid before → before.scan.position ≠ 0 →
      atBodyStop file.prefixBytes before.scan.position stop = false →
      read file.prefixBytes ctx before catalog procedures = after → before.scan.position < after.scan.position →
      ∃ piece, Composition file ctx catalog static layout lengths before piece after ∧ property piece ∧ valid after) :
    (∃ code, Composition file ctx catalog static layout lengths input code out ∧ property code ∧ valid out) ∧
      atBodyStop file.prefixBytes out.scan.position stop = true ∧ input.scan.position ≤ out.scan.position ∧
      (required = true → input.scan.position < out.scan.position) := by
  obtain ⟨⟨_, source, _⟩, stopped, forward, nonempty⟩ :=
    (fileFrame file ctx catalog procedures).original read input stop required run positive
  exact ⟨reading_composition source initial empty append statement, stopped, forward, nonempty⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ApplicationTail
