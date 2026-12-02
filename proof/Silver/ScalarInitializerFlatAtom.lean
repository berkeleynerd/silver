module

public import Silver.ScalarInitializerFlatMasks
public import Silver.ScalarInitializerFlatArray

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.AtomSource
open PackageBindings ScalarFunctions ScalarReadEffects Predicate
open ScalarFunctions.Initializers.PackageNoCalls (head)

def masks (f : Frame) (text : Source) (r : QualifiedNames.Reference) : Bool :=
  sameName ⟨1, text⟩ ⟨f.maskFirst, f.maskAfter⟩ (head r) ||
    sameName ⟨1, text⟩ ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ (head r)

def projectedNames (f : Frame) : Environment :=
  ScalarMetadata.readingNames f.names f.declarationCount (FlowReader.coveringFlow f.names f.facts)

/-- The no-user-call arm retains the original two masks and selects the bounds
of each resolved scalar from the physical flow. All three indexing modes use
the caller's table and its original element reader. -/
def noCallAtom (f : Frame) (text : Source) (p : Nat) (mode : ArrayReadMode)
    (array : Frame → Source → Nat → Nat → FullResult) : FullResult :=
  let start := skip text p
  let r := readReference text start
  let slot := lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter
  let target := if r.qualifierFirst = 0 then ArrayBindings.lookup text f.arrays.items r.first r.after else 0
  let n := ScalarLiteral.read text start
  if start = 0 ∨ text.length < start then fullInvalid
  else if n.after ≠ 0 then fullLiteralResult n false
  else if r.after = 0 then fullInvalid
  else if masks f text r then fullInvalid
  else if slot ≠ 0 then
    let declared := binding f.names slot
    let value := binding (projectedNames f) slot
    ⟨⟨r.after, value.bounds.normalize, 1, declared.isStatic⟩,
      OutputReadEffects.bindingBody.eval OutputReadEffects.modelCalls
        ⟨f.catalog, f.watch, ⟨declared.first, declared.after⟩, .integer, decide (r.qualifierFirst ≠ 0), none, 0, noReads⟩⟩
  else if r.qualifierFirst ≠ 0 then fullInvalid
  else if symbol text r.after 39 ≠ 0 then ⟨ArrayAttributes.read text p f.names f.arrays f.maskFirst f.maskAfter false, noReads⟩
  else if target = 0 ∨ mode = .noElements ∨ (mode = .mutableElements ∧ (ArrayBindings.binding f.arrays.items target).mutable = false) then fullInvalid
  else array f text r.after target

private theorem evalChoice (test : Prop) [Decidable test] (yes no : Value) (calls : Calls)
    (f : Frame) (text : Source) (p : Nat) (locals : Locals) (mode : ArrayReadMode) (number : ScalarLiteral.Result) :
    (if test then yes else no).eval calls f text p locals mode number =
      if test then yes.eval calls f text p locals mode number else no.eval calls f text p locals mode number := by
  split <;> rfl

set_option backward.dsimp.instances true

theorem noCallBranches (user array) (f : Frame) (text : Source) (p : Nat) (mode : ArrayReadMode)
    (role : f.catalog.role = .noUserCalls) :
    evaluate (modelCalls user array) f text p mode = noCallAtom f text p mode array := by
  let r := readReference text (skip text p)
  let slot := lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter
  have select (hit : slot ≠ 0) : binding (projectedNames f) slot = FlowReader.bindingAt f.names f.facts f.declarationCount slot :=
    FlowReader.projected_binding _ _ _ _ (Nat.pos_of_ne_zero hit) (lookup_bound text f.names r.first r.after r.qualifierFirst r.qualifierAfter)
  simp only [evaluate, implementation, Body.eval, afterLiteral, Alternatives.select, evalChoice]
  simp +instances only [Guard.eval, Value.eval, locals, modelCalls, noCallAtom, masks, role, ne_eq, not_true_eq_false,
    false_and, decide_false, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte,
    show readReference text (skip text p) = r from rfl,
    show lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter = slot from rfl,
    show (if r.qualifierFirst = 0 then _ else _) = head r from rfl]
  by_cases hit : slot ≠ 0
  · simp only [hit, not_false_eq_true, ↓reduceIte, select hit]
  · simp only [hit, ↓reduceIte]


/-- The one-mask grammar is recovered only when the physical execution-context
mask is absent or exactly the separate reader mask. -/
theorem inertMasks {f : Frame} {text : Source} (valid : ValidText text)
    (mask : ValidMask text f.maskFirst f.maskAfter)
    (inert : f.execContext.maskFirst = 0 ∨
      (f.execContext.maskFirst = f.maskFirst ∧ f.execContext.maskAfter = f.maskAfter))
    {p : Nat} (present : (QualifiedNames.read text p).after ≠ 0) :
    masks f text (QualifiedNames.read text p) =
      QualifiedNames.masked text (QualifiedNames.read text p) f.maskFirst f.maskAfter := by
  unfold masks
  rcases inert with zero | ⟨first, after⟩
  · have absent (name : NameSpan) : sameName ⟨1, text⟩ ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ name = false := by
      simp only [zero, sameName, validName, Nat.lt_irrefl, false_and, and_false, decide_false, Bool.false_and]
    rw [absent, Bool.or_false, headMask valid mask present]
  · rw [first, after, Bool.or_self, headMask valid mask present]

end Silver.ScalarExpression.Native.OutputReader.AtomSource
