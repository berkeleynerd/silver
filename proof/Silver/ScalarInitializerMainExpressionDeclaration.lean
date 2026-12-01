module

public import Silver.ScalarInitializerMainExpression

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainWalk

private theorem openedEnd {calls : FunctionBodyNative.Calls} {text outer frame first after mark arguments}
    (opened : fixedAfter text frame.position "(" false ≠ 0)
    (accepted : (FunctionBodyNative.run calls text outer frame first after mark arguments).position ≠ 0) :
    let installed := parameterFrame text frame
    installed.position ≠ 0 ∧ outer.position <
      (calls.expression text (boundContext frame installed) installed.position mark (localCatalog frame)).after := by
  simp only [FunctionBodyNative.run, FunctionBodyNative.implementation, FunctionBodyNative.Tree.eval,
    FunctionBodyNative.Frame.initial, decide_eq_true opened, ↓reduceIte,
    FunctionBodyNative.Guard.eval, decide_eq_true_eq] at accepted
  split at accepted
  · exact False.elim (accepted rfl)
  · split at accepted
    · exact False.elim (accepted rfl)
    · rename_i installed
      split at accepted
      · exact False.elim (accepted rfl)
      · rename_i later
        exact ⟨installed, Nat.lt_of_not_ge later⟩

/-- A successful original declaration with a parenthesized body supplies the
actual body, its source reader and its complete native result. -/
theorem expressionAt {p : MainWalk.Program} {s : MainWalk.Cursor} (file : p.file.Valid)
    (valid : Expressions.ValidState p.file.prefixBytes s.parser) (first : p.file.first ≤ s.parser.position)
    (catalog : MainCatalog.At p.file.prefixBytes p.library s.parser s.functions)
    (physical : p.function.expression = expression p.file)
    (opened : fixedAfter p.file.prefixBytes (functionHeaderFrame p.file.prefixBytes s.parser p.arguments).position "(" false ≠ 0)
    (accepted : (FunctionBodyNative.declaration p.function p.file.prefixBytes s.parser p.arguments).position ≠ 0) :
    ∃ body, MainWalk.ExpressionAt p s body := by
  let text := p.file.prefixBytes
  let h := functionHeaderFrame text s.parser p.arguments
  let installed := parameterFrame text h
  let c := boundContext h installed
  let visible := localCatalog h
  let mark := functionHeaderResult text s.parser p.arguments
  let read := ExpressionFunctions.readBody (localReaders p.file s.functions c visible) (callerAt c) s.functions.closed installed.position
    (initialFlow c) (RoutineReturn.domain mark)
  obtain ⟨header, success⟩ := FunctionBodyNative.declaration_header valid accepted
  obtain ⟨bound, ends⟩ := openedEnd opened success
  obtain ⟨allowed, params, result, bodyStart, _⟩ := FunctionBodyNative.declaration_stages accepted
  have checked : localHeaderChecks text s.parser p.arguments := ⟨allowed, params, result, bodyStart, bound⟩
  have start := Nat.le_trans first (Nat.le_of_lt (localHeader_advances valid checked))
  have projected : p.function.expression text c installed.position mark visible =
      NativeBody.projected ⟨c, visible, none⟩ read := by
    rw [physical]
    exact expressionResult file s.functions header catalog.locals bound start
  change s.parser.position < (p.function.expression text c installed.position mark visible).after at ends
  rw [projected] at ends
  cases source : read with
  | none =>
    rw [source] at ends
    exact False.elim (Nat.not_lt_zero _ ends)
  | some b =>
    rw [source] at ends projected
    have later : s.parser.position < b.after := ends
    refine ⟨b, valid, ?_, ?_, projected⟩
    · exact PackageShape.reached_declaration_original (expressionGrammar file s.functions header bound)
        (ScalarMetadata.initial_compatible _ _ _) (initial_path_bounded c)
    · change (if localHeaderChecks text s.parser p.arguments then
        do let b ← read; if s.parser.position < b.after then some b else none
      else none) = some b
      rw [ite_eq_left checked, source]
      exact ite_eq_left later

end Silver.ScalarFunctions.Initializers.MainPhysical
