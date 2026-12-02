module

public import Silver.ScalarCallConditionNativeTextSuffix
public import Silver.ScalarCallConditionNativeRouted

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Predicate ScalarReadEffects NativeText

/-- The reference Integer parser supplies the ordinary cursor-return law on
all bounded positions, including rejected reads. -/
theorem integer_result_advances {text : Source} (origin : ReadEffects.Context)
    (g : Grammar text IntegerOperand) (bodies : Bodies) (flow : Flow) (lower : Nat) :
    IntegerAdvances text lower (fun q => integerResult origin bodies flow (g.read q)) := by
  intro q _ bound
  by_cases failed : (integerResult origin bodies flow (g.read q)).after = 0
  · exact Or.inl failed
  · obtain ⟨v, row⟩ := OutputStatement.integer_at g origin bodies flow bound failed
    apply Or.inr
    rw [row.cursor]
    exact g.bounds bound row.source

theorem physical_character_branch {file : OriginalFile} (origin : ReadEffects.Context)
    (g : Grammar file.prefixBytes IntegerOperand) (bodies : Bodies) (flow : Flow)
    (names : NamesBoundsValid origin.names.names)
    (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    (facts : ActiveFlow) (p : Nat) (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (actual : Nat → ScalarExpression.Native.FullResult)
    (same : IntegerSuffix file.prefixBytes p actual (fun q => integerResult origin bodies flow (g.read q))) :
    characterBody.fromReader file.prefixBytes (CharacterAtom.read file.prefixBytes origin.names actual) p facts =
      characterBody.fromReader file.prefixBytes
        (CharacterAtom.read file.prefixBytes origin.names (fun q => integerResult origin bodies flow (g.read q))) p facts := by
  apply character_relation_suffix file.prefixBytes origin.names facts p actual _ bound same
    (integer_result_advances origin g bodies flow p)
  by_cases failed : (CharacterAtom.read file.prefixBytes origin.names
      (fun q => integerResult origin bodies flow (g.read q)) p).after = 0
  · exact Or.inl failed
  · obtain ⟨v, row, fields, _⟩ := positive_character_fields origin g bodies flow names integers start bound failed
    apply Or.inr
    rw [fields.cursor]
    exact (textGrammar origin.names g .character).bounds bound row.source

/-- Bind the physical String scanner's own step and return contracts to the
reference parser using only the remaining Integer source suffix. This covers
both sides of a String comparison and preserves full result/read fields. -/
theorem physical_string_branch {file : OriginalFile} (frame : Frame) (bytes : frame.text = file.prefixBytes)
    (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand) (bodies : Bodies) (flow : Flow)
    (names : NamesBoundsValid origin.names.names)
    (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    (facts : ActiveFlow) (p : Nat) (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (actual : Nat → ScalarExpression.Native.FullResult) (calls : WorkerSource.Calls)
    (equations : WorkerSource.Equations calls file.prefixBytes origin.names.elaborating
      (fun q => ValueAtom.read file.prefixBytes origin.names q actual))
    (returns : WorkerSource.Returns calls file.prefixBytes)
    (same : IntegerSuffix file.prefixBytes p actual (fun q => integerResult origin bodies flow (g.read q))) :
    stringBody.eval (fun _ q _ => calls.expression q) frame p facts =
      stringBody.eval (fun _ q _ => expression file.prefixBytes origin.names.elaborating
        (StringWalk.atomAt origin g bodies flow) q) frame p facts := by
  apply string_relation_suffix frame facts p _ _ (bytes.symm ▸ bound)
  · intro q past bounded
    apply equations.expression_suffix returns q (bytes ▸ bounded)
    intro i later limit
    exact ValueAtom.read_suffix file.prefixBytes origin.names i p actual _ (Nat.le_trans past later)
      same (integer_result_advances origin g bodies flow p)
  · by_cases failed : (expression file.prefixBytes origin.names.elaborating
        (StringWalk.atomAt origin g bodies flow) p).after = 0
    · exact Or.inl failed
    · obtain ⟨v, row, cursor, _⟩ := positive_string_fields origin g bodies flow names integers start bound failed
      apply Or.inr
      rw [cursor, bytes]
      exact (textGrammar origin.names g .string).bounds bound row.source

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
