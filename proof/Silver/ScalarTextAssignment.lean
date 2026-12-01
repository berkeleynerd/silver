module

public import Silver.ScalarOutputTextStatements
public import Silver.ScalarCallReadEffectCalls

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment
open Compose Predicate Initializers

inductive Form
  | whole
  | character
  | element (index : Initializers.Component IntegerOperand)

def Form.kind : Form → TextKind
  | .whole => .string
  | .character | .element _ => .character

def Form.matches (row : Bindings.BindingInfo) : Form → Bool
  | .whole => !row.isCharacter
  | .character => row.isCharacter
  | .element _ => !row.isCharacter && !row.dynamic

structure Payload where
  target : Nat
  form : Form
  value : Parsed TextReading

def Payload.infer (p : Payload) (ctx : ParseContext) (bodies : Bodies) (flow : Flow) : Option LengthSummary :=
  p.value.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx)
    (checkAt (expressionActualOps (callerAt ctx)) p.value.value.entries bodies) flow

def Payload.valueObligations (p : Payload) (ctx : ParseContext) (bodies : Bodies) (flow : Flow) : List Obligation :=
  p.value.value.term.term.lengthObligations (TextNames.ofBindings ctx.names)
    (checkAt (expressionActualOps (callerAt ctx)) p.value.value.entries bodies)
    (expressionCallObligations (callerAt ctx) p.value.value.entries bodies) flow

def Form.check (ctx : ParseContext) (bodies : Bodies) (flow : Flow) (row : Bindings.BindingInfo)
    (length : LengthSummary) : Form → Option (List Obligation)
  | .whole =>
    if fitsLengthSummary flow.path length && equalLengthSummary flow.path length row.bound.summary then
      some [.stringRange flow.path length, .intervalLength flow.path length row.bound.summary]
    else none
  | .character => if length = oneCharacter then some [] else none
  | .element index => do
      let checker := checkAt (expressionActualOps (callerAt ctx)) index.parsed.value.entries bodies
      let indices ← index.term.infer checker flow
      if length = oneCharacter ∧ StringIndexing.indexCheck row.firstIndex (BindingInfo.objectBounds row).length indices = true then
        let calls := expressionCallObligations (callerAt ctx) index.parsed.value.entries bodies
        some (index.term.obligations checker calls flow ++ [.scalar (.stringIndex row.firstIndex (BindingInfo.objectBounds row).length indices)])
      else none

def Payload.check (p : Payload) (ctx : ParseContext) (static : Bodies) (flow : Flow) : Option (List Obligation) := do
  let row ← ctx.names.get p.target
  if ctx.pure || !row.mutable || !(p.form.matches row) then none else
    let length ← p.infer ctx static flow
    let extra ← p.form.check ctx static flow row length
    return p.valueObligations ctx static flow ++ extra

theorem Payload.checked {p ctx static flow checks} (ok : Payload.check p ctx static flow = some checks) :
    ∃ row length extra, ctx.names.get p.target = some row ∧ ctx.pure = false ∧ row.mutable = true ∧
      p.form.matches row = true ∧ p.infer ctx static flow = some length ∧
      p.form.check ctx static flow row length = some extra ∧ checks = p.valueObligations ctx static flow ++ extra := by
  obtain ⟨row, found, next⟩ := Option.bind_eq_some_iff.mp ok
  split at next
  · contradiction
  · rename_i ready
    have guards : ctx.pure = false ∧ row.mutable = true ∧ p.form.matches row = true := by
      simpa [Bool.or_eq_true, Bool.not_eq_true', not_or, and_assoc] using ready
    obtain ⟨length, inferred, rest⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨extra, matched, answer⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨row, length, extra, found, guards.1, guards.2.1, guards.2.2, inferred, matched, (Option.some.inj answer).symm⟩

theorem Form.discharged {ctx bodies flow row length form checks} (ok : Form.check ctx bodies flow row length form = some checks) :
    Predicate.discharged checks = true := by
  cases form with
  | whole =>
    simp only [Form.check] at ok
    split at ok
    · rename_i accepted; cases ok
      simpa only [Predicate.discharged, List.all_cons, List.all_nil, Bool.and_true, Obligation.discharge] using accepted
    · contradiction
  | character =>
    simp only [Form.check] at ok
    split at ok
    · cases ok; rfl
    · contradiction
  | element index =>
    simp only [Form.check] at ok
    obtain ⟨indices, inferred, extra⟩ := Option.bind_eq_some_iff.mp ok
    split at extra
    · rename_i accepted; cases extra
      rw [Predicate.discharged_append, index.term.obligations_discharge (expressionCallObligations_complete (callerAt ctx) index.parsed.value.entries bodies) inferred, Bool.true_and]
      simpa only [Predicate.discharged, List.all_cons, List.all_nil, Bool.and_true, Obligation.discharge,
        Integer.Obligation.discharge] using accepted.2
    · contradiction

theorem Payload.discharged {p ctx bodies flow checks} (checked : Payload.check p ctx bodies flow = some checks) :
    Predicate.discharged checks = true := by
  obtain ⟨row, len, extra, _, _, _, _, inferred, accepted, rfl⟩ := Payload.checked checked
  rw [Predicate.discharged_append]
  exact Bool.and_eq_true_iff.mpr
    ⟨p.value.value.term.term.lengthObligations_discharge (expressionCallObligations_complete (callerAt ctx) p.value.value.entries bodies) inferred, Form.discharged accepted⟩

def Payload.bytes (p : Payload) (ctx : ParseContext) (bodies : Bodies) (state : State) : Option Source :=
  p.value.value.term.term.evaluateBytes ((TextNames.ofBindings ctx.names).byteStore state.values)
    (evaluateAt (expressionActualOps (callerAt ctx)) p.value.value.entries bodies) state

/-- The index and replacement are evaluated against the same incoming store.
The element write changes a single byte at the object's actual lower bound. -/
def Payload.evaluate (p : Payload) (ctx : ParseContext) (bodies : Bodies) (state : State) : Option Source :=
  match p.form with
  | .whole | .character => p.bytes ctx bodies state
  | .element index => do
    let row ← ctx.names.get p.target
    let i ← index.term.evaluate (evaluateAt (expressionActualOps (callerAt ctx)) index.parsed.value.entries bodies) state
    if StringIndexing.indexValid row.firstIndex (state.values p.target).length i then
      let [byte] ← p.bytes ctx bodies state | none
      some (StringIndexing.replace (state.values p.target) row.firstIndex i byte)
    else none

def Form.IndexOriginal (file : OriginalFile) (caller : Caller) : Form → Prop
  | .whole | .character => True
  | .element i => Facts file caller ExpressionActual.integer i.start i.parsed

private theorem store_fits {ctx : ParseContext} {state : State} {target : Nat} {row : Bindings.BindingInfo} {bytes : Source}
    (fits : Bindings.Fits ctx.names.shape state.input state.values) (found : ctx.names.get target = some row)
    (size : bytes.length = row.bound.length state.input.length) (printable : Bindings.Printable bytes) :
    Bindings.Fits ctx.names.shape state.input (Bindings.put state.values target bytes) := by
  intro i cell selected
  by_cases same : i = target
  · subst i
    rw [Bindings.BindingEnvironment.shape, found] at selected
    cases selected
    exact ⟨by simpa [Bindings.put, Bindings.BindingInfo.cell] using size, by simpa [Bindings.put] using printable⟩
  · simpa only [Bindings.put, same, ↓reduceIte] using fits i cell selected

private theorem single_byte {bytes : Source} (length : bytes.length = 1) : ∃ b, bytes = [b] := by
  cases bytes with
  | nil => contradiction
  | cons b rest =>
    cases rest with
    | nil => exact ⟨b, rfl⟩
    | cons c rest => simp at length

theorem Payload.evaluated {file : OriginalFile} {ctx : ParseContext} {g : Grammar file.prefixBytes IntegerOperand}
    {p : Payload} {point static reached flow state checks} (start : file.first ≤ point) (bounded : point ≤ file.prefixBytes.length + 1)
    (rhs : (textGrammar ctx g p.form.kind).At point p.value) (lhs : p.form.IndexOriginal file (callerAt ctx))
    (integers : g.Original (callerAt ctx) ExpressionActual.integer) (names : NamesBoundsValid ctx.names)
    (same : SameDeclarations static reached) (safe : ∀ id body, reached id = some body → ∀ f, body.Sound ((callerAt ctx).Allows f))
    (path : flow.path.Bounded) (allowed : (callerAt ctx).Allows flow state) (admitted : p.check ctx static flow = some checks) :
    ∃ bytes, p.evaluate ctx reached state = some bytes ∧ Bindings.Fits ctx.names.shape state.input (Bindings.put state.values p.target bytes) := by
  obtain ⟨row, length, extra, found, _, _, typed, inferred, checked, _⟩ := Payload.checked admitted
  obtain ⟨bs, run, printable, within⟩ := OutputStatement.text_execution start bounded rhs integers names same safe path allowed inferred
  have rhsRun : p.bytes ctx reached state = some bs := run
  obtain ⟨_, permitted⟩ := allowed.2.2
  have shape : ctx.names.shape p.target = some row.cell := by simp [Bindings.BindingEnvironment.shape, found]
  have old := allowed.2.1 p.target row.cell shape
  have fixed := names _ _ found
  cases form : p.form with
  | whole =>
    rw [form, Form.check] at checked
    split at checked
    · rename_i good
      have size := equalLengthSummary_sound permitted.1 within (Bool.and_eq_true_iff.mp good).2
      exact ⟨bs, by simpa [evaluate, form] using rhsRun,
        store_fits allowed.2.1 found (size.trans (row.bound.summary_length _)) printable⟩
    · contradiction
  | character =>
    rw [form, Form.check] at checked
    split at checked
    · rename_i one
      have exactChar : bs.length = 1 := by simpa [one, oneCharacter, LengthSummary.ofExact_contains,
        Bindings.Bound.summary, Bindings.Summary.length] using within
      have char : row.isCharacter = true := by simpa only [form, Form.matches] using typed
      have props := fixedBoundsValid_character (char ▸ fixed.2.2)
      exact ⟨bs, by simpa [evaluate, form] using rhsRun,
        store_fits allowed.2.1 found (by simpa [Bindings.BindingInfo.bound, props.1, props.2.1, Bindings.Bound.length] using exactChar) printable⟩
    · contradiction
  | element index =>
    rw [form] at checked typed lhs
    simp only [Form.check] at checked
    obtain ⟨indices, range, tail⟩ := Option.bind_eq_some_iff.mp checked
    split at tail
    · rename_i guards
      have exactChar : bs.length = 1 := by simpa [guards.1, oneCharacter, LengthSummary.ofExact_contains,
        Bindings.Bound.summary, Bindings.Summary.length] using within
      obtain ⟨b, eq⟩ := single_byte exactChar
      rw [checkAt_declarations _ _ same] at range
      have original : Facts file (callerAt ctx) ExpressionActual.integer index.start index.parsed := lhs
      obtain ⟨i, readIndex, inside⟩ := index.term.sound (checked_execution (expressionActualOps_sound _) original.readable safe) allowed range
      change index.term.evaluate (evaluateAt (expressionActualOps (callerAt ctx)) index.parsed.value.entries reached) state = some i at readIndex
      have dynamic : row.dynamic = false := by simpa [Form.matches] using (Bool.and_eq_true_iff.mp typed).2
      have storage : (state.values p.target).length = row.staticLength := by
        simpa [Bindings.BindingInfo.cell, Bindings.BindingInfo.bound, dynamic, Bindings.Bound.length] using old.1
      have valid := StringIndexing.indexCheck_sound guards.2 inside
      rw [BindingInfo.boundsValid_length fixed dynamic, ← storage] at valid
      refine ⟨StringIndexing.replace (state.values p.target) row.firstIndex i b, ?_,
        store_fits allowed.2.1 found ((StringIndexing.replace_length _ row.firstIndex i b).trans old.1)
        (StringIndexing.replace_printable old.2 (printable b (by simp [eq])))⟩
      simp only [evaluate, form, found, Bind.bind, Option.bind, readIndex, valid, ↓reduceIte, rhsRun, eq]
    · contradiction

end Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment
