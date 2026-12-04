module

public import Silver.ScalarInitializerPackageObjectNative
public import Silver.ApplicationPackageObjectRows

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose Predicate ApplicationPackageDeclarations ApplicationPackageObjectRows

/-- The name and type stages have installed these written header fields
before either initializer is read. -/
def Frame.Marked (s : Frame) : Prop :=
  s.result.object.name = ⟨s.first, s.last⟩ ∧
  s.result.object.mark.bounds = s.constraint.bounds ∧
  s.result.object.constantObject = decide (s.constantEnd ≠ 0)

theorem name_named {calls s out} (read : nameStep calls s = some out) :
    out.result.object.name = ⟨out.first, out.last⟩ := by
  unfold nameStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

theorem type_marked {calls s out} (named : s.result.object.name = ⟨s.first, s.last⟩)
    (read : typeStep calls s = some out) : out.Marked := by
  unfold typeStep at read
  repeat' first | (solve | cases read <;> exact ⟨named, rfl, rfl⟩) |
    (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

theorem scalar_appended {calls : Calls} {s out : Frame}
    (append : calls.base.appendScalar = fun names row => names ++ [row])
    (marked : s.Marked) (integer : s.result.object.mark.kind = .integer)
    (read : scalarStep calls s = some out) :
    Appended s.result.object.frame ⟨s.first, s.last⟩ out.result.object := by
  dsimp only [scalarStep] at read
  split at read
  · contradiction
  · rename_i checked
    have capacity : s.result.object.frame.scalarNames.length ≠ ScalarExpression.maxBindings :=
      fun full => checked (by simp only [full, decide_true, Bool.or_true])
    cases read
    refine ⟨marked.1, ?_, fun flag => False.elim (by simp only [integer, reduceCtorEq] at flag), ?_⟩
    · intro _
      refine ⟨decide (s.constantEnd ≠ 0) && (scalarValue calls s).isStatic, ?_, rfl⟩
      rw [append]
      simp only [marked.2.1, marked.2.2, ne_eq, decide_not, Bool.not_not]
    · intro bounded
      rw [append]
      simp only [List.length_append, List.length_singleton]
      omega

theorem boolean_appended {calls : Calls} {s out : Frame}
    (marked : s.Marked) (boolean : s.result.object.mark.kind = .boolean)
    (read : booleanStep calls s = some out) :
    Appended s.result.object.frame ⟨s.first, s.last⟩ out.result.object := by
  unfold booleanStep at read
  repeat' first | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)
  all_goals try contradiction
  all_goals
    cases read
    refine ⟨marked.1, fun integer => False.elim (by simp only [boolean, reduceCtorEq] at integer), ?_, fun bounded => bounded⟩
    intro _
    refine ⟨!s.localObject, ?_, rfl⟩
    simp only [marked.2.2, ne_eq, decide_not, Bool.not_not]

theorem finish_appended {calls : Calls} {s : Frame} {base : ParserState} {name : PackageBindings.NameSpan}
    (rows : Appended base name s.result.object)
    (accepted : (finish calls s).object.frame.position ≠ 0) :
    Appended base name (finish calls s).object := by
  dsimp only [finish] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i advances
    rw [ite_eq_right advances]
    exact ⟨rows.nameEq, rows.integerStorage, rows.booleanStorage, rows.scalarCapacity⟩

/-- The original call installs exactly one new scalar row after its actual
hidden frame. Existing compaction and source-identity layout proofs consume
this storage relation; initializer meaning is proved separately. -/
theorem source_appended {calls text frame info localObject catalog}
    (append : calls.base.appendScalar = fun names row => names ++ [row])
    (accepted : (run calls text frame info localObject catalog).object.frame.position ≠ 0) :
    ∃ named typed value,
      nameStep calls (initial calls text frame info localObject catalog) = some named ∧
      typeStep calls named = some typed ∧
      (if typed.result.object.mark.kind = .integer then scalarStep calls typed else booleanStep calls typed) = some value ∧
      Appended typed.result.object.frame ⟨typed.first, typed.last⟩
        (run calls text frame info localObject catalog).object := by
  obtain ⟨named, typed, value, first, second, last, done, _⟩ := source accepted
  have marked := type_marked (name_named first) second
  have rows : Appended typed.result.object.frame ⟨typed.first, typed.last⟩ value.result.object := by
    cases kind : typed.result.object.mark.kind with
    | integer =>
      rw [ite_eq_left kind] at last
      exact scalar_appended append marked kind last
    | boolean =>
      simp only [kind, reduceCtorEq, ↓reduceIte] at last
      exact boolean_appended marked kind last
  refine ⟨named, typed, value, first, second, last, ?_⟩
  rw [← done]
  exact finish_appended rows (done ▸ accepted)

end Silver.ScalarFunctions.Initializers.PackageObjectNative
