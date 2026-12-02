module

public import Silver.ScalarCallConditionNativeStringReplay

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Integer NativeText StringReader Predicate ScalarReadEffects OutputStatement
open ScalarExpression (SymbolAt)

private theorem tail_stops {text : Source} {g : Grammar text TextReading} {v z}
    (suffix : TailAt (ampersands text) g (fun _ => TextReading.concatenate) v z) :
    ¬∃ n, SymbolAt text z.after 38 n := by
  induction suffix with
  | stop no => rintro ⟨n,mark⟩; exact no ⟨n,(),mark⟩
  | next _ _ _ ih => exact ih

private theorem string_stops {text : Source} {ctx : ParseContext} {g : Grammar text IntegerOperand} {p v}
    (bound : p ≤ text.length + 1) (source : (textGrammar ctx g .string).At p v) : fixedAfter text v.after "&" false = 0 := by
  obtain ⟨n,atDepth⟩ := (textGrammar_iff bound).mp (((textGrammar ctx g .string).recognizes bound).mpr source)
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨_,_,tail⟩ := atDepth
    have stopped := tail_stops tail
    apply Classical.byContradiction
    intro found
    exact stopped ⟨_,symbol_of_fixed (by decide) (by decide) ((textGrammar ctx g .string).bounds bound source).2 rfl found⟩

/-- Once the original String grammar, individual operand budget and total
static length are checked, the written prefix calculation decides precisely
whether the physical scanner reaches the end of that operand. -/
theorem original_string_cursor {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (checker : Checker) (metadata : NamesBoundsValid origin.names.names)
    (counted : ∀ p v, g.At p v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    {p : Nat} {v : Parsed TextReading} {size : LengthSummary} (awake : p ≠ 0) (bound : p ≤ text.length + 1)
    (source : (textGrammar origin.names g .string).At p v) (covered : ComponentChecks origin.names bodies flow v.value.term.components checker)
    (inferred : v.value.term.term.inferLength (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow = some size)
    (cap : size.staticLength ≤ maxSourceLength) (count : textOperandCount v.value.term.term ≤ maxExpressionOperands) :
    let read := StringWalk.atomAt origin g bodies flow
    (expression text origin.names.elaborating read p).after =
      if StringPrefixes.operand origin.names.elaborating .string (TextNames.ofBindings origin.names.names) (callerAt origin.names)
        checker flow v.value.term.term then v.after else 0 := by
  let read := StringWalk.atomAt origin g bodies flow
  have parsed := textGrammar_original bound (((textGrammar origin.names g .string).recognizes bound).mpr source)
  have minimum := Nat.le_trans (StringReader.ordered _ inferred) cap
  let initial : Fields := {}
  have visit := StringWalk.visit_syntax origin g bodies flow checker origin.names.elaborating metadata counted
    parsed.source rfl bound covered size inferred initial noReads 0 awake (fun _ => rfl) (by simpa [initial] using count)
    (by simpa [initial] using cap) (by simpa [initial] using minimum)
  let term := v.value.term.term
  let allowed := StringPrefixes.operand origin.names.elaborating .string (TextNames.ofBindings origin.names.names)
    (callerAt origin.names) checker flow term
  change (tail text origin.names.elaborating read (StringWalk.state initial p 0 true noReads)).after = if allowed then v.after else 0
  cases visit with
  | rejected enabled failed halted =>
    have bad : allowed = false := by
      simp only [allowed,StringPrefixes.operand,enabled,Bool.not_true,Bool.false_or]
      change (StringPrefixes.scan _ _ _ _ term (prefixEstimate initial)).isSome = false
      rw [failed]; rfl
    rw [bad,halted]; rfl
  | readTo out reads _ _ geometry reached =>
    have ok : allowed = true := by
      cases enabled : origin.names.elaborating with
      | false => simp [allowed,StringPrefixes.operand,enabled]
      | true =>
        simp only [allowed,StringPrefixes.operand,enabled,Bool.not_true,Bool.false_or]
        change (StringPrefixes.scan _ _ _ _ term (prefixEstimate initial)).isSome = true
        rw [geometry enabled]; rfl
    have later := ((textGrammar origin.names g .string).bounds bound source).1
    rw [ok,reached,StringWalk.finished (by omega) (string_stops bound source)]
    rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
