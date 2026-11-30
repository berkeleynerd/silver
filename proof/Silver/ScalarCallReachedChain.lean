module

public import Silver.ScalarCallReachedTextReader
public import Silver.ScalarInitializerOccurrenceTables

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate

/-- The full prefix is retained as the left operand, including every original
call site. The physical join has the cursor of its last right operand. -/
def ConditionReading.join (left right : ConditionReading) (op : ChainKind) (incoming : ActiveFlow) : ConditionReading :=
  let branches := chainJoin left.result right.result op incoming
  ⟨left.original.binary (logicalTerm op) right.original, branches.whenTrue, branches.whenFalse⟩

theorem ConditionReading.join_result (left right : ConditionReading) (op : ChainKind) (incoming : ActiveFlow) :
    (left.join right op incoming).result = chainJoin left.result right.result op incoming := by
  cases op <;> rfl

structure ConditionReading.Valid (file : OriginalFile) (ctx : ParseContext) (model : ActiveFlow → Flow)
    (bodies : Bodies) (start : Nat) (incoming : ActiveFlow) (reading : ConditionReading) : Prop where
  progress : start < reading.original.after
  bounded : reading.original.after ≤ file.prefixBytes.length + 1
  source : Facts file (callerAt ctx) ExpressionActual.boolean start reading.original
  branches : ActiveBranches ctx model incoming
    (checkAt (expressionActualOps (callerAt ctx)) reading.original.value.entries bodies)
    reading.original.value.term reading.result

/-- Transport each operand's successful check to the table that records the
calls of both original operands. The right operand can have a different
incoming flow after a short-circuit operator. -/
theorem ConditionReading.Valid.pair_branches {file : OriginalFile} {ctx : ParseContext}
    {model : ActiveFlow → Flow} {bodies start next first second} {left right : ConditionReading}
    (l : left.Valid file ctx model bodies start first) (r : right.Valid file ctx model bodies next second)
    (apart : left.original.after ≤ next) :
    let checker := checkAt (expressionActualOps (callerAt ctx))
      (left.original.value.entries ++ right.original.value.entries) bodies
    ActiveBranches ctx model first checker left.original.value.term left.result ∧
      ActiveBranches ctx model second checker right.original.value.term right.result := by
  let a : Initializers.Component BooleanOperand := ⟨start, left.original⟩
  let b : Initializers.Component BooleanOperand := ⟨next, right.original⟩
  let cs := [a, b]
  have originals : ∀ c ∈ cs, Facts file (callerAt ctx) ExpressionActual.boolean c.start c.parsed := by
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · exact l.source
    · obtain rfl := List.mem_singleton.mp later
      exact r.source
  have order : cs.Pairwise (fun x y => x.parsed.after ≤ y.start) := by
    simpa [cs, a, b] using apart
  let checker := checkAt (expressionActualOps (callerAt ctx))
    (left.original.value.entries ++ right.original.value.entries) bodies
  have lift {p facts} {reading : ConditionReading}
      (valid : reading.Valid file ctx model bodies p facts)
      (member : (⟨p, reading.original⟩ : Initializers.Component _) ∈ cs) :
      ActiveBranches ctx model facts checker reading.original.value.term reading.result := by
    let noInputs : State := ⟨Bindings.emptyValues, [], false, Integer.emptyStore, Boolean.emptyStore⟩
    have equal := (Initializers.boolean_component_results originals order member bodies bodies (model facts) noInputs).1
    refine ⟨?_, valid.branches.compatible, valid.branches.bounded⟩
    have same := valid.branches.checked
    change reading.original.value.term.analyze (callerAt ctx) _ _ =
      reading.original.value.term.analyze (callerAt ctx) (checkAt _ (Initializers.componentEntries cs) bodies) _ at equal
    rw [← same]
    simpa only [Initializers.componentEntries, cs, a, b, List.flatMap_cons, List.flatMap_nil, List.append_nil] using equal.symm
  exact ⟨lift l List.mem_cons_self, lift r (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem ConditionReading.Valid.join {file : OriginalFile} {ctx : ParseContext} {model : ActiveFlow → Flow} {bodies}
    {start next} {incoming : ActiveFlow} {left right : ConditionReading} (op : ChainKind)
    (mapped : ∀ a b, model (a.join b) = (model a).join (model b))
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount incoming)
    (within : incoming.path.Bounded) (apart : left.original.after ≤ next)
    (l : ConditionReading.Valid file ctx model bodies start incoming left)
    (r : ConditionReading.Valid file ctx model bodies next (chainContext left.result op incoming) right) :
    (left.join right op incoming).Valid file ctx model bodies start incoming := by
  obtain ⟨leftBranches, rightBranches⟩ := l.pair_branches r apart
  refine ⟨Nat.lt_trans l.progress (Nat.lt_of_le_of_lt apart r.progress), r.bounded, ?_, ?_⟩
  · exact binary_facts l.source r.source (Nat.le_of_lt l.progress) apart (Nat.le_of_lt r.progress)
      (fun x y => by cases op <;> exact ⟨x, y⟩)
      (fun k seen => by cases op <;> exact List.mem_append.mp seen)
  · rw [ConditionReading.join_result]
    exact ActiveBranches.chain op mapped base compatible within
      leftBranches rightBranches

def chainPrefixAllowed (text : Source) (start after : Nat) (previous : Option ChainKind) (op : ChainKind) : Bool :=
  (previous.isNone || previous == some op) && (op != .eagerXor || xorFree text start after)

def chainRightAllowed (text : Source) (start after : Nat) (op : ChainKind) : Bool :=
  op != .eagerXor || xorFree text start after

/-- The next source relation observes the selected physical flow, including
for the second and subsequent operators of a homogeneous chain. -/
inductive ReachedTailAt {text : Source} (atom : ActiveFlow → Nat → ConditionReading → Prop)
    (start : Nat) (incoming : ActiveFlow) : Option ChainKind → ConditionReading → ConditionReading → Prop
  | stop {previous} {left : ConditionReading} : (¬ ∃ next op, (logical text).At left.original.after next op) →
      ReachedTailAt atom start incoming previous left left
  | next {previous} {left : ConditionReading} {next op right final} : (logical text).At left.original.after next op →
      chainPrefixAllowed text start left.original.after previous op = true →
      atom (chainContext left.result op incoming) next right →
      chainRightAllowed text next right.original.after op = true →
      ReachedTailAt atom start incoming (some op) (left.join right op incoming) final →
      ReachedTailAt atom start incoming previous left final

def readReachedTail (text : Source) (readAtom : ActiveFlow → Nat → Option ConditionReading) (start : Nat)
    (incoming : ActiveFlow) (previous : Option ChainKind) (left : ConditionReading) : Option ConditionReading :=
  match (logical text).read left.original.after with
  | none => some left
  | some (next, op) =>
    if chainPrefixAllowed text start left.original.after previous op then
      match readAtom (chainContext left.result op incoming) next with
      | none => none
      | some right =>
        if chainRightAllowed text next right.original.after op then
          if _ : text.length + 1 - right.original.after < text.length + 1 - left.original.after then
            readReachedTail text readAtom start incoming (some op) (left.join right op incoming)
          else none
        else none
    else none
termination_by text.length + 1 - left.original.after

structure ConditionGrammar (text : Source) where
  read : ActiveFlow → Nat → Option ConditionReading
  At : ActiveFlow → Nat → ConditionReading → Prop
  recognizes : ∀ {facts p r}, p ≤ text.length + 1 → (read facts p = some r ↔ At facts p r)
  bounds : ∀ {facts p r}, p ≤ text.length + 1 → At facts p r →
    p < r.original.after ∧ r.original.after ≤ text.length + 1

theorem readReachedTail_sound {text : Source} {g : ConditionGrammar text} {start incoming previous}
    {left final : ConditionReading} (bounded : left.original.after ≤ text.length + 1)
    (read : readReachedTail text g.read start incoming previous left = some final) :
    ReachedTailAt (text := text) g.At start incoming previous left final := by
  rw [readReachedTail] at read
  split at read
  · cases read
    exact .stop (((logical text).absent_iff bounded).mp (by assumption))
  · rename_i next op token
    split at read
    · rename_i prefixOk
      split at read
      · contradiction
      · rename_i right selected
        split at read
        · rename_i rightOk
          split at read
          · have mark := ((logical text).recognizes bounded).mp token
            have gap := (logical text).bounds bounded mark
            have source := (g.recognizes gap.2).mp selected
            exact .next mark prefixOk source rightOk (readReachedTail_sound (g.bounds gap.2 source).2 read)
          · contradiction
        · contradiction
    · contradiction
termination_by text.length + 1 - left.original.after
decreasing_by assumption

theorem ReachedTailAt.complete {text : Source} {g : ConditionGrammar text} {start incoming previous left final}
    (source : ReachedTailAt (text := text) g.At start incoming previous left final)
    (bounded : left.original.after ≤ text.length + 1) :
    readReachedTail text g.read start incoming previous left = some final ∧
      left.original.after ≤ final.original.after ∧ final.original.after ≤ text.length + 1 := by
  induction source with
  | stop absent => exact ⟨by rw [readReachedTail, ((logical text).absent_iff bounded).mpr absent], Nat.le_refl _, bounded⟩
  | @next prev left next op right final token prefixOk child rightOk tail ih =>
    have gap := (logical text).bounds bounded token
    have rightSpan := g.bounds gap.2 child
    obtain ⟨found, later, last⟩ := ih rightSpan.2
    change right.original.after ≤ final.original.after at later
    refine ⟨?_, by omega, last⟩
    rw [readReachedTail, ((logical text).recognizes bounded).mpr token]
    simp only [prefixOk, (g.recognizes gap.2).mpr child, rightOk, ↓reduceIte]
    split
    · exact found
    · omega

def conditionChain {text : Source} (g : ConditionGrammar text) : ConditionGrammar text where
  read := fun facts p => (g.read facts p).bind (readReachedTail text g.read p facts none)
  At := fun facts p final => ∃ head, g.At facts p head ∧ ReachedTailAt (text := text) g.At p facts none head final
  recognizes := by
    intro facts p final bounded
    constructor
    · intro read
      obtain ⟨head, first, tail⟩ := Option.bind_eq_some_iff.mp read
      have source := (g.recognizes bounded).mp first
      exact ⟨head, source, readReachedTail_sound (g.bounds bounded source).2 tail⟩
    · rintro ⟨head, first, tail⟩
      exact Option.bind_eq_some_iff.mpr ⟨head, (g.recognizes bounded).mpr first, (tail.complete (g.bounds bounded first).2).1⟩
  bounds := by
    rintro facts p final bounded ⟨head, first, tail⟩
    have initial := g.bounds bounded first
    have last := (tail.complete initial.2).2
    exact ⟨Nat.lt_of_lt_of_le initial.1 last.1, last.2⟩

/-- Validity for each source-selected atom, including when reached after an
earlier guard has refined the physical branch flow. -/
def ConditionGrammar.Valid {file : OriginalFile} (g : ConditionGrammar file.prefixBytes)
    (ctx : ParseContext) (model : ActiveFlow → Flow) (bodies : Bodies) : Prop :=
  ∀ {p facts reading}, file.first ≤ p → p ≤ file.prefixBytes.length + 1 →
    ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts → facts.path.Bounded →
    g.At facts p reading → reading.Valid file ctx model bodies p facts

theorem conditionChain_valid {file : OriginalFile} {g : ConditionGrammar file.prefixBytes}
    {ctx : ParseContext} {model : ActiveFlow → Flow} {bodies : Bodies}
    (mapped : ∀ a b, model (a.join b) = (model a).join (model b))
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (atoms : g.Valid ctx model bodies) : (conditionChain g).Valid ctx model bodies := by
  rintro start facts reading started bounded compatible within ⟨head, source, tail⟩
  have valid := atoms started bounded compatible within source
  clear source
  generalize (none : Option ChainKind) = previous at tail
  induction tail with
  | stop => exact valid
  | next token _ child _ _ ih =>
    have gap := (logical file.prefixBytes).bounds valid.bounded token
    have right := atoms (Nat.le_trans started (Nat.le_of_lt (Nat.lt_trans valid.progress gap.1))) gap.2
      (chainContext_closed _ compatible valid.branches.compatible)
      (chainContext_closed (P := fun flow => flow.path.Bounded) _ within valid.branches.bounded) child
    exact ih (valid.join _ mapped base compatible within (Nat.le_of_lt gap.1) right)

end Silver.ScalarFunctions.Occurrence.Mixed
