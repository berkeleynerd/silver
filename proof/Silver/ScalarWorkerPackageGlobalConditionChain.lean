module

public import Silver.ScalarWorkerPackageGlobalRelations
public import Silver.StaticBooleanConditionAgreement

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open BooleanElaboration.Native (closedReader)
open ArrayBindings.InitializerCells

private abbrev Static := BooleanElaboration.Native.Result

private def SavedOutcomes (s : ParserState) (r : ConditionResult) : Prop :=
  InitialValues s r.whenTrue ∧ InitialValues s r.whenFalse

private theorem saved_selected {s left incoming} (l : SavedOutcomes s left) (i : InitialValues s incoming)
    (op : ChainKind) : InitialValues s (chainContext left op incoming) := by
  cases op <;> first | exact l.1 | exact l.2 | exact i

private theorem saved_joined {s left right incoming} (l : SavedOutcomes s left) (r : SavedOutcomes s right)
    (i : InitialValues s incoming) (fixed : ScalarExpression.ElaboratedEnvironment s.scalarNames) (op : ChainKind) :
    SavedOutcomes s (chainJoin left right op incoming) := by
  cases op with
  | shortAnd => exact ⟨r.1, l.2.join r.2 fixed⟩
  | shortOr => exact ⟨l.1.join r.1 fixed, r.2⟩
  | eagerAnd | eagerOr | eagerXor => exact ⟨i, i⟩

private theorem combined_value (left right : ConditionNative.Result) (incoming : ActiveFlow) (op : ChainKind) :
    ((tailBody.combined.select op).eval incoming left right).value = chainJoin left.value right.value op incoming := by
  cases op <;> rfl

private theorem prefix_guard (t : Source) (p l : Nat) (previous op : ChainKind) (seen : Bool) :
    (((prior previous seen).isSome && decide (prior previous seen ≠ some op)) ||
        (decide (op = .eagerXor) && !xorFree t p l)) =
      ((seen && previous != op) || XorSpan.prefix.eval t op p l 0 0) := by
  cases previous <;> cases op <;> cases seen <;> rfl

private theorem right_guard (t : Source) (q r : Nat) (op : ChainKind) :
    (r = 0 ∨ (op = .eagerXor ∧ xorFree t q r = false)) ↔
      (decide (r = 0) || XorSpan.rhs.eval t op 0 0 q r) = true := by
  cases op <;> simp [XorSpan.eval]

private abbrev RelationReads (lib : PhysicalLibrary) (file : OriginalFile) (s : ParserState)
    (first last : Nat) (cells : Storage) (p : Nat) : Prop :=
  ∀ q, p ≤ q → q ≤ file.prefixBytes.length + 1 → ∀ g,
    Predicate.Native.ValidFlow (initializerContext s first last) g → InitialValues s g →
    (closedReader .relation file.prefixBytes s q).after ≠ 0 →
    StageAgreement s (closedReader .relation file.prefixBytes s q).after
      (lib.models.read .relation (conditionInputs file s first last cells).frame q g).value
      (Predicate.readRelation file.prefixBytes (initializationContext s first last) q g)

/-- Follow the successful static loop. At each visited operator the two
admission readers can still reject the same nested XOR span. -/
private theorem tail_stage {file s first last cells} (h : ConditionFrame file s first last cells)
    (lib : PhysicalLibrary) {p : Nat} (positive : 0 < p) (bound : p ≤ file.prefixBytes.length + 1)
    (incoming : ActiveFlow) (valid : Predicate.Native.ValidFlow (initializerContext s first last) incoming)
    (stored : InitialValues s incoming) (relation : RelationReads lib file s first last cells p)
    {selected : Option ChainKind} {input output : Static}
    (run : BooleanElaboration.Native.TailExec BooleanElaboration.Native.modelImports (closedReader .relation)
      file.prefixBytes s selected input output) (present : output.after ≠ 0)
    (left : ConditionNative.Result) (previous : ChainKind) (seen : Bool)
    (cursor : left.value.after = input.after) (origin : p ≤ left.value.after)
    (within : left.value.after ≤ file.prefixBytes.length + 1)
    (slot : Workers.Slot (conditionInputs file s first last cells) incoming.count left)
    (leftValues : SavedOutcomes s left.value) :
    StageAgreement s output.after
      (lib.models.tail (conditionInputs file s first last cells).frame left previous seen incoming p).value
      (Predicate.conditionTail file.prefixBytes (initializationContext s first last) left.value
        (prior previous seen) incoming [] p) := by
  let a := conditionInputs file s first last cells
  let t := file.prefixBytes
  let c := initializationContext s first last
  have nz : left.value.after ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le positive origin)
  have domain : a.tailDomain left incoming p :=
    ⟨h.ready, slot.shape.1 ▸ slot, within, valid, slot.shape.1.symm, bound⟩
  have physical := (lib.equations.chain a).tail left previous seen incoming p domain
  have inherited := Predicate.Native.tail_unfold t c left.value (prior previous seen) incoming [] p
    h.ready.1 h.ready.2.1.1 within
  change StageAgreement s output.after (lib.models.tail a.frame left previous seen incoming p).value
    (Predicate.conditionTail t c left.value (prior previous seen) incoming [] p)
  rw [physical, inherited]
  cases run with
  | finished step =>
    obtain ⟨stop, finish⟩ := BooleanElaboration.Native.tail_finished_positive step present
    have ended : chainOperator t left.value.after = none := cursor ▸ stop
    simp only [TailBody.eval, Predicate.Native.tailStep, nz, ↓reduceIte, show a.frame.text = t from rfl, ended]
    exact .accepted rfl (cursor.trans (congrArg BooleanElaboration.Native.Result.after finish).symm) leftValues.1 leftValues.2
  | @next input middle output step rest =>
    obtain ⟨op, token, _, progress, nextResult⟩ := BooleanElaboration.Native.tail_next_source step
    let q := chainAfter t left.value.after op
    let g := chainContext left.value op incoming
    let right := lib.models.read .relation a.frame q g
    let old := Predicate.readRelation t c q g
    let combined := (tailBody.combined.select op).eval incoming left right
    have readOp : chainOperator t left.value.after = some op := cursor ▸ token
    have nextToken : (logical t).read left.value.after = some (q, op) := by
      rw [logical_eq, readOp]; rfl
    have window := (logical t).bounds within (((logical t).recognizes within).mp nextToken)
    have qnz : q ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_of_lt_of_le positive origin) window.1)
    have rightAfter : input.after < (closedReader .relation t s q).after := by
      change input.after < (closedReader .relation t s (chainAfter t input.after op)).after at progress
      simpa only [q, cursor] using progress
    have nextAfter : middle.after = (closedReader .relation t s q).after := by
      have eq := congrArg BooleanElaboration.Native.Result.after nextResult
      change middle.after = (closedReader .relation t s (chainAfter t input.after op)).after at eq
      simpa only [q, cursor] using eq
    have success : (closedReader .relation t s q).after ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) rightAfter)
    have rightBounds := BooleanElaboration.Native.closedReader_bounds t s .relation q window.2 success
    have context := slot.selected op valid rfl
    have agreed := relation q (Nat.le_trans origin (Nat.le_of_lt window.1)) window.2 g context.1
      (saved_selected leftValues stored op) success
    change StageAgreement s (closedReader .relation t s q).after right.value old at agreed
    have common : left.value.after < (closedReader .relation t s q).after := cursor ▸ rightAfter
    have joint : combined.value = chainJoin left.value right.value op incoming := combined_value ..
    have selectedFlow : (tailBody.rightFlow.select op).eval incoming left Bool.noConfusion = g :=
      tail_rightFlow left op incoming
    simp only [TailBody.eval, Predicate.Native.tailStep, nz, ↓reduceIte, show a.frame.text = t from rfl, readOp,
      prefix_guard, show chainAfter t left.value.after op = q from rfl, qnz, selectedFlow,
      show chainContext left.value op incoming = g from rfl,
      show lib.models.read .relation a.frame q g = right from rfl, show Predicate.readRelation t c q g [] = old from rfl]
    by_cases bad : ((seen && previous != op) || XorSpan.prefix.eval t op p left.value.after 0 0) = true
    · simp only [bad, ↓reduceIte]; exact .rejected rfl rfl
    · simp only [bad, Bool.false_eq_true, ↓reduceIte]
      cases agreed with
      | rejected l r =>
        simp only [l, r, decide_true, Bool.true_or, true_or, ↓reduceIte]
        exact .rejected rfl rfl
      | accepted same afterRight yes no =>
        rw [← same]
        simp only [right_guard]
        by_cases rhs : (decide (right.value.after = 0) || XorSpan.rhs.eval t op 0 0 q right.value.after) = true
        · simp only [rhs, ↓reduceIte]; exact .rejected rfl rfl
        · simp only [rhs, Bool.false_eq_true, ↓reduceIte]
          rw [← joint]
          have rc : Workers.Slot a incoming.count right :=
            lib.contracts.condition.model_slot .relation ⟨h.ready, window.2, context.1, context.2.symm⟩
          have nextCursor : combined.value.after = middle.after := by
            rw [joint, show (chainJoin left.value right.value op incoming).after = right.value.after by cases op <;> rfl]
            exact afterRight.trans nextAfter.symm
          have saved : SavedOutcomes s combined.value :=
            joint ▸ saved_joined leftValues ⟨yes, no⟩ stored h.elaborated op
          exact tail_stage h lib positive bound incoming valid stored relation rest present combined op true
            nextCursor (by rw [nextCursor, nextAfter]; exact Nat.le_trans origin (Nat.le_of_lt common))
            (by rw [nextCursor, nextAfter]; exact rightBounds.2)
            (slot.joined h.ready rc op valid rfl) saved
termination_by file.prefixBytes.length + 1 - left.value.after
decreasing_by
  rw [nextCursor, nextAfter]
  have limit : (closedReader .relation t s q).after ≤ file.prefixBytes.length + 1 := rightBounds.2
  omega

/-- Compare the original condition through every reached relation, including
the shared rejection of a nested XOR. A successful comparison preserves both
complete outcome flows and the exact static-reader cursor. -/
theorem ConditionFrame.condition_stage {file s first last cells} (h : ConditionFrame file s first last cells)
    (lib : PhysicalLibrary) (p : Nat) (f : ActiveFlow) (positive : 0 < p) (bound : p ≤ file.prefixBytes.length + 1)
    (flow : Predicate.Native.ValidFlow (initializerContext s first last) f) (stored : InitialValues s f)
    (present : (closedReader .condition file.prefixBytes s p).after ≠ 0)
    (relation : ∀ q, p ≤ q → q ≤ file.prefixBytes.length + 1 → ∀ g,
      Predicate.Native.ValidFlow (initializerContext s first last) g → InitialValues s g →
      (closedReader .relation file.prefixBytes s q).after ≠ 0 →
      StageAgreement s (closedReader .relation file.prefixBytes s q).after
        (lib.models.read .relation (conditionInputs file s first last cells).frame q g).value
        (Predicate.readRelation file.prefixBytes (initializationContext s first last) q g)) :
    StageAgreement s (closedReader .condition file.prefixBytes s p).after
      (lib.models.read .condition (conditionInputs file s first last cells).frame p f).value
      (Predicate.readCondition file.prefixBytes (initializationContext s first last) p f) := by
  let a := conditionInputs file s first last cells
  let t := file.prefixBytes
  let c := initializationContext s first last
  let initial := closedReader .relation t s p
  let output := closedReader .condition t s p
  let left := lib.models.read .relation a.frame p f
  let old := Predicate.readRelation t c p f
  have executed : BooleanElaboration.Native.ConditionExec BooleanElaboration.Native.modelImports (closedReader .relation) t s p output := by
    change BooleanElaboration.Native.ConditionExec _ _ _ _ _ (closedReader .condition t s p)
    rw [BooleanElaboration.Native.closed_stage_equation t s .condition p bound]
    exact BooleanElaboration.Native.runCondition_execution _ t s p bound
      (fun q limit => (BooleanElaboration.Native.closedReader_bounds t s .relation q limit).limit)
  change (if initial.after = 0 then output = BooleanElaboration.Native.invalid else _) at executed
  by_cases headZero : initial.after = 0
  · rw [ite_eq_left headZero] at executed
    exact False.elim (present (congrArg BooleanElaboration.Native.Result.after executed))
  · rw [ite_eq_right headZero] at executed
    have window := BooleanElaboration.Native.closedReader_bounds t s .relation p bound headZero
    have agreed := relation p (Nat.le_refl _) bound f flow stored headZero
    change StageAgreement s initial.after left.value old at agreed
    have domain : a.outputDomain p f f.count := ⟨h.ready, bound, flow, rfl⟩
    have m := (lib.equations.chain a).condition p f domain
    have n := Predicate.Native.condition_unfold t c p f [] h.ready.1 h.ready.2.1.1 bound
    change StageAgreement s output.after (lib.models.read .condition a.frame p f).value (Predicate.readCondition t c p f)
    rw [m,n]
    simp only [ConditionBody.eval, show lib.models.read .relation a.frame p f = left from rfl,
      show Predicate.readRelation t c p f [] = old from rfl]
    cases agreed with
    | rejected l r =>
      simp only [l, r, ↓reduceIte]; exact .rejected rfl rfl
    | accepted same cur yes no =>
      rw [← same]
      have nz : left.value.after ≠ 0 := cur ▸ headZero
      simp only [nz, ↓reduceIte]
      have tail := tail_stage h lib positive bound f flow stored relation executed present left .shortAnd false cur
        (cur ▸ Nat.le_of_lt window.1) (cur ▸ window.2)
        (lib.contracts.condition.model_slot .relation domain) ⟨yes, no⟩
      change StageAgreement s output.after (lib.models.tail a.frame left .shortAnd false f p).value
        (Predicate.conditionTail t c left.value none f [] p) at tail
      cases tail with
      | rejected l r =>
        simp only [l, r, ↓reduceIte]; exact .rejected rfl rfl
      | accepted eq afterTail yesFinal noFinal =>
        have leftNz : (lib.models.tail a.frame left .shortAnd false f p).value.after ≠ 0 :=
          fun zero => present (afterTail.symm.trans zero)
        have rightNz : (Predicate.conditionTail t c left.value none f [] p).after ≠ 0 :=
          fun zero => leftNz ((congrArg ConditionResult.after eq).trans zero)
        simp only [leftNz, rightNz, ↓reduceIte]
        exact .accepted eq afterTail yesFinal noFinal

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
