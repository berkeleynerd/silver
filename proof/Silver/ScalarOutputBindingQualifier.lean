module

public import Silver.ScalarOutputAtomSource

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.AtomSource
open Predicate PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarReadEffects

/-- Both native lookups scan from the last active row. A successful return
identifies a row that passed the qualifier test, even on shadowed names. -/
private theorem selected_test {scan : Nat → Nat} {name qualifier : Nat → Bool} {bad : Prop} [Decidable bad]
    (zero : scan 0 = 0) (step : ∀ n, scan (n + 1) = if bad then 0 else
      if name (n + 1) && qualifier (n + 1) then n + 1 else scan n)
    (n : Nat) (found : scan n ≠ 0) : qualifier (scan n) = true := by
  induction n with
  | zero => exact False.elim (found zero)
  | succ n ih =>
    by_cases rejected : bad
    · simp [step, rejected] at found
    · by_cases matchedRow : (name (n + 1) && qualifier (n + 1)) = true
      · rw [step, ite_eq_right rejected, ite_eq_left matchedRow]
        simp only [Bool.and_eq_true] at matchedRow
        exact matchedRow.2
      · rw [step, ite_eq_right rejected, ite_eq_right matchedRow] at found ⊢
        exact ih found

private theorem same_qualification {text : Source} {rowFirst rowAfter refFirst refAfter}
    (matched : QualifiedNames.qualifierMatches text rowFirst rowAfter refFirst refAfter = true) :
    decide (refFirst ≠ 0) = decide (rowFirst ≠ 0) := by
  by_cases bare : refFirst = 0
  · simp [QualifiedNames.qualifierMatches, bare] at matched
    simp [bare, matched]
  · simp [QualifiedNames.qualifierMatches, bare] at matched
    simp [bare, Nat.ne_of_gt matched.1]

theorem scalar_qualification (text : Source) (names : Environment) (ref : QualifiedNames.Reference)
    (slot : Nat) (selected : lookup text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter = slot)
    (found : slot ≠ 0) : decide (ref.qualifierFirst ≠ 0) = decide ((binding names slot).qualifierFirst ≠ 0) := by
  subst slot
  let scan := fun n => lookupFrom text names ref.first ref.after n ref.qualifierFirst ref.qualifierAfter
  let name := fun n => Named.equalName text (binding names n).first (binding names n).after ref.first ref.after
  let qualifier := fun n => QualifiedNames.qualifierMatches text (binding names n).qualifierFirst
    (binding names n).qualifierAfter ref.qualifierFirst ref.qualifierAfter
  exact same_qualification (rowAfter := (binding names (scan names.length)).qualifierAfter)
    (refAfter := ref.qualifierAfter) (text := text) (selected_test (scan := scan) (name := name) (qualifier := qualifier)
      (bad := ref.first = 0 ∨ ref.after ≤ ref.first) rfl (fun _ => rfl) names.length found)

theorem boolean_qualification (text : Source) (names : BooleanBindings.Environment) (ref : QualifiedNames.Reference)
    (slot : Nat) (selected : BooleanBindings.lookup text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter = slot)
    (found : slot ≠ 0) : decide (ref.qualifierFirst ≠ 0) = decide ((BooleanBindings.binding names slot).qualifierFirst ≠ 0) := by
  subst slot
  let scan := fun n => BooleanBindings.lookupFrom text names ref.first ref.after n ref.qualifierFirst ref.qualifierAfter
  let name := fun n => Named.equalName text (BooleanBindings.binding names n).first (BooleanBindings.binding names n).after ref.first ref.after
  let qualifier := fun n => QualifiedNames.qualifierMatches text (BooleanBindings.binding names n).qualifierFirst
    (BooleanBindings.binding names n).qualifierAfter ref.qualifierFirst ref.qualifierAfter
  exact same_qualification (rowAfter := (BooleanBindings.binding names (scan names.length)).qualifierAfter)
    (refAfter := ref.qualifierAfter) (text := text) (selected_test (scan := scan) (name := name) (qualifier := qualifier)
      (bad := ref.first = 0 ∨ ref.after ≤ ref.first) rfl (fun _ => rfl) names.length found)

theorem scalar_effect (f : Frame) (text : Source) (p : Nat) (mode : ArrayReadMode) (loc : Locals)
    (user array) (num : ScalarLiteral.Result) (names : ParseContext) (tables : names.scalarNames = f.names)
    (selected : lookup text f.names loc.reference.first loc.reference.after loc.reference.qualifierFirst loc.reference.qualifierAfter = loc.index)
    (found : loc.index ≠ 0) :
    (Value.scalar.eval (modelCalls user array) f text p loc mode num).reads =
      ReadEffects.scalarRead ⟨names, f.catalog, f.watch⟩ loc.index := by
  have bounded := lookup_bound text f.names loc.reference.first loc.reference.after loc.reference.qualifierFirst loc.reference.qualifierAfter
  rw [selected] at bounded
  have same := scalar_qualification text f.names loc.reference loc.index selected found
  simp only [ReadEffects.scalarRead, tables, Nat.pos_of_ne_zero found, bounded, and_self, ↓reduceIte,
    Value.eval, modelCalls, same]
  exact OutputReadEffects.binding_collector _ names

theorem boolean_effect (ctx : ReadEffects.Context) (text : Source) (ref : QualifiedNames.Reference) (i : Nat)
    (selected : BooleanBindings.lookup text ctx.names.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter = i)
    (found : i ≠ 0) :
    let row := BooleanBindings.binding ctx.names.booleanNames i
    OutputReadEffects.bindingBody.eval OutputReadEffects.modelCalls
      ⟨ctx.catalog, ctx.watch, ⟨row.first, row.after⟩, .boolean, decide (ref.qualifierFirst ≠ 0), none, 0, noReads⟩ =
      ReadEffects.booleanRead ctx i := by
  have bound := BooleanBindings.lookup_bound text ctx.names.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  rw [selected] at bound
  have same := boolean_qualification text ctx.names.booleanNames ref i selected found
  simp only [ReadEffects.booleanRead, Nat.pos_of_ne_zero found, bound, and_self, ↓reduceIte, same]
  exact OutputReadEffects.binding_collector _ ctx.names

end Silver.ScalarExpression.Native.OutputReader.AtomSource
