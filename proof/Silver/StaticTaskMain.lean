module

public import Silver.StaticTaskInventory

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
open Compose PackageBindings ApplicationPackageNames

set_option maxRecDepth 100000

/-- The sole statement must consume the null keyword and its semicolon.
The closing name and last semicolon are followed only by trivia. -/
def NullMain (text : Source) (start : Nat) (unitName name : NameSpan) : Prop :=
  let first := skipAt text (tokenAfter text start (.word "with"))
  let last := nameAfter text first
  let entry := skipAt text (tokenAfter text (tokenAfter text last (.symbol ";")) (.word "procedure"))
  let after := tokenAfter text entry (.word "main")
  let p := sparkPragmaAfter text (tokenAfter text after (.word "is"))
  let next := tokenAfter text (tokenAfter text (tokenAfter text p (.word "begin")) (.word "null")) (.symbol ";")
  let done := tokenAfter text (tokenAfter text (tokenAfter text next (.word "end")) (.word "main")) (.symbol ";")
  sameName (metadataText text) ⟨first, last⟩ unitName = true ∧
    name = ⟨entry, after⟩ ∧ next ≠ 0 ∧ skipAt text done = text.length + 1

private theorem null_consumed {text next}
    (ok : skipAt text (tokenAfter text (tokenAfter text (tokenAfter text next (.word "end"))
      (.word "main")) (.symbol ";")) = text.length + 1) : next ≠ 0 := by
  intro zero
  subst next
  change 0 = text.length + 1 at ok
  omega

/-- Keep the result of the name test and the statement cursor abstract
while eliminating the two early exits. No reduction through the lexer is
needed to recognize a nonempty return value. -/
private theorem selected_null (text : Source) (agreed : Bool) (span : NameSpan) (next : Nat)
    (name : NameSpan)
    (selected : (if !agreed then {} else if skipAt text
      (tokenAfter text (tokenAfter text (tokenAfter text next (.word "end")) (.word "main"))
        (.symbol ";")) = text.length + 1 then span else {}) = name)
    (live : name ≠ {}) :
    agreed = true ∧ name = span ∧ next ≠ 0 ∧ skipAt text
      (tokenAfter text (tokenAfter text (tokenAfter text next (.word "end")) (.word "main"))
        (.symbol ";")) = text.length + 1 := by
  cases agreed with
  | false => exact (live selected.symm).elim
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at selected
    split at selected
    · rename_i done
      exact ⟨rfl, selected.symm, null_consumed (text := text) (next := next) done, done⟩
    · exact (live selected.symm).elim

theorem main_source {text start unitName name} (selected : taskMain text start unitName = name)
    (live : name ≠ {}) : NullMain text start unitName name := by
  let first := skipAt text (tokenAfter text start (.word "with"))
  let last := nameAfter text first
  let entry := skipAt text (tokenAfter text (tokenAfter text last (.symbol ";")) (.word "procedure"))
  let after := tokenAfter text entry (.word "main")
  let p := sparkPragmaAfter text (tokenAfter text after (.word "is"))
  let next := tokenAfter text (tokenAfter text (tokenAfter text p (.word "begin")) (.word "null")) (.symbol ";")
  have result := selected_null text (sameName (metadataText text) ⟨first, last⟩ unitName)
    ⟨entry, after⟩ next name
  dsimp only [taskMain, Main.eval, mainBody, Lexeme.token, takeAll, List.foldl_cons,
    List.foldl_nil] at selected
  dsimp only [next, p, after, entry, last, first] at result
  dsimp only [NullMain]
  exact result selected live

end Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
