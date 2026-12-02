module

public import Silver.ScalarExecutableTextOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Packages Initializers ApplicationPackages TextAssignment

private theorem assignedLength {ctx : ParseContext} {bodies : Bodies} {flow : Flow} {row length form checks}
    (checked : Form.check ctx bodies flow row length form = some checks) {state : State}
    (allowed : (callerAt ctx).Allows flow state) {n} (size : length.Contains state.input.length n) : n ≤ maxSourceLength := by
  have one (isOne : length = oneCharacter) : n ≤ maxSourceLength := by
    have exactSize : n = 1 := by simpa [isOne, oneCharacter, LengthSummary.ofExact_contains,
      Bindings.Bound.summary, Bindings.Summary.length] using size
    exact exactSize ▸ (by decide : 1 ≤ maxSourceLength)
  cases form with
  | whole =>
    simp only [Form.check] at checked
    split at checked
    · rename_i ok
      obtain ⟨_, permits⟩ := allowed.2.2
      exact Nat.le_trans size.2.2 (fitsLengthSummary_sound permits.1 size (Bool.and_eq_true_iff.mp ok).1)
    · contradiction
  | character =>
    simp only [Form.check] at checked
    split at checked <;> first | exact one (by assumption) | contradiction
  | element index =>
    obtain ⟨_, _, out⟩ := Option.bind_eq_some_iff.mp checked
    split at out
    · rename_i ok; exact one ok.1
    · contradiction

/-- An element assignment uses the actual object's lower bound at the
evaluated component index. All nested calls in the address use that same store. -/
def AddressBounds (ctx : ParseContext) (static reached : Bodies) (store : TextStore) (state : State) (target : Nat) :
    TextAssignment.Form → Prop
  | .whole | .character => True
  | .element index => TableBounds ctx static reached store state index.parsed.value.entries ∧
      ∃ i, index.term.evaluate (evaluateAt (expressionActualOps (callerAt ctx)) index.parsed.value.entries reached) state = some i ∧
        StringIndexing.indexValid (store target).bounds.first (store target).bounds.length i

def AddressSites (file : OriginalFile) (ctx : ParseContext) : TextAssignment.Form → Prop
  | .whole | .character => True
  | .element index => EntriesAt (HeaderEntry file.prefixBytes ctx.names) index.parsed.value.entries

theorem addressSites {file : OriginalFile} {s : TextAssignment.Site file} {name form} (address : AddressAt s name form)
    (ready : s.Ready) (sites : EntryGrammar (HeaderEntry file.prefixBytes s.ctx.names) s.grammar) : AddressSites file s.ctx form := by
  cases address with
  | whole | character => trivial
  | element index =>
    have opened := symbol_extent (name.source.extent ready.bounded).2 index.head.openAt
    exact sites (index.start ▸ opened.2) index.index.source

private theorem addressBounds {file : OriginalFile} {s : TextAssignment.Site file} {name form reached store state}
    (address : AddressAt s name form) (ready : s.Ready) (runtime : TextRuntime s.ctx s.static reached store state)
    (sites : AddressSites file s.ctx form)
    (allowed : (callerAt s.ctx).Allows s.flow state) : AddressBounds s.ctx s.static reached store state name.target form := by
  cases address with
  | whole | character => trivial
  | @element c lo stop index =>
    have named := name.source.extent ready.bounded
    have opened := symbol_extent named.2 index.head.openAt
    have bound : c.start ≤ file.prefixBytes.length + 1 := index.start ▸ opened.2
    have start : file.first ≤ c.start := by rw [index.start]; exact Nat.le_trans ready.start (Nat.le_of_lt (Nat.lt_trans named.1 opened.1))
    have original := ready.original start bound index.index.source
    have table := runtime.table (file := file) original.readable sites
    have check : c.term.infer (checkAt (expressionActualOps (callerAt s.ctx)) c.parsed.value.entries s.static) s.flow = some lo.bounds :=
      index.index.inferred
    rw [checkAt_declarations _ _ runtime.declarations] at check
    obtain ⟨i, read, fits⟩ := c.term.sound (checked_execution (expressionActualOps_sound _) original.readable runtime.callees) allowed check
    have fixed : (TextNames.ofBindings s.ctx.names).fixed name.target = some (BindingInfo.objectBounds name.info) := by
      simp [TextNames.fixed, TextNames.ofBindings, name.source.typed, index.head.fixed]
    have bounds := (runtime.frame.fits.fixed fixed).2
    exact ⟨table, i, read, bounds.symm ▸ StringIndexing.indexCheck_sound index.bounds fits⟩

/-- The whole, Character and indexed element forms evaluate the original RHS
against the reached store and retain every object's declaration endpoints when
installing the resulting bytes. -/
theorem assignmentBoundsAt {file : OriginalFile} {s : TextAssignment.Site file} {p after reached store state}
    (source : TextAssignment.At s p after) (ready : s.Ready) (values : EntriesAt (HeaderEntry file.prefixBytes s.ctx.names) p.value.value.entries)
    (addressAt : AddressSites file s.ctx p.form)
    (runtime : TextRuntime s.ctx s.static reached store state) (allowed : (callerAt s.ctx).Allows s.flow state) :
    ∃ rhs written, OperandBounds s.ctx s.static reached store state p.value rhs ∧
      AddressBounds s.ctx s.static reached store state p.target p.form ∧
      p.evaluate s.ctx reached state = some written ∧
      HeaderTextFrame s.ctx.names (store.withValues (Bindings.put state.values p.target written))
        {state with values := Bindings.put state.values p.target written} := by
  obtain ⟨written, ran, fit⟩ := source.evaluated ready runtime.declarations runtime.callees allowed
  cases source with
  | step name form v _ _ address start bound rhs checks _ =>
    obtain ⟨_, checked⟩ := checks
    obtain ⟨_, length, _, _, _, _, _, inferred, accepted, _⟩ := Payload.checked checked
    obtain ⟨bytes, operand⟩ := runtime.operandAt rhs start bound ready.original values ready.path allowed inferred
      (fun _ size => assignedLength accepted allowed size)
    exact ⟨bytes, written, operand, addressBounds address ready runtime addressAt allowed, ran,
      runtime.frame.withValues {state with values := Bindings.put state.values name.target written} rfl fit⟩

theorem assignmentSites {file : OriginalFile} {s : TextAssignment.Site file} {p after}
    (source : TextAssignment.At s p after) (ready : s.Ready) (lengths : s.lengths = initializerLengths file.prefixBytes s.ctx) :
    EntriesAt (HeaderEntry file.prefixBytes s.ctx.names) p.value.value.entries ∧ AddressSites file s.ctx p.form := by
  have sites : EntryGrammar (HeaderEntry file.prefixBytes s.ctx.names) s.grammar := by
    unfold TextAssignment.Site.grammar
    rw [lengths]
    exact reachedIntegerEntries .allElements _
  cases source with
  | step _ _ _ _ _ address _ bound rhs _ _ =>
    exact ⟨textEntries rhs bound sites, addressSites address ready sites⟩

theorem assignmentBounds {file : OriginalFile} {s : TextAssignment.Site file} {p after reached store state}
    (source : TextAssignment.At s p after) (ready : s.Ready) (lengths : s.lengths = initializerLengths file.prefixBytes s.ctx)
    (runtime : TextRuntime s.ctx s.static reached store state) (allowed : (callerAt s.ctx).Allows s.flow state) :
    ∃ rhs written, OperandBounds s.ctx s.static reached store state p.value rhs ∧
      AddressBounds s.ctx s.static reached store state p.target p.form ∧
      p.evaluate s.ctx reached state = some written ∧
      HeaderTextFrame s.ctx.names (store.withValues (Bindings.put state.values p.target written))
        {state with values := Bindings.put state.values p.target written} := by
  obtain ⟨values, address⟩ := assignmentSites source ready lengths
  exact assignmentBoundsAt source ready values address runtime allowed

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
