module

public import Silver.ScalarInitializerMainFromHeader

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence

/-- Read_Declarations sees the argument-form flag. Its operation depends on
the presence of a process argument; the fallback bytes belong to execution. -/
noncomputable def readDeclarations (file : OriginalFile) (s : State) (arguments : Bool)
    (info : PackageBindings.Metadata) : State :=
  declarations (originalMain file info.stateSchema .empty {} (if arguments then some [] else none) info) s

private theorem argumentInput {text before fallback after} (arg : ArgumentAt text before fallback after) : before.position ≠ 0 := by
  intro zero
  cases arg with
  | @argument parts _ partsEq allowed _ _ _ =>
    have first := (newNameAllowed_span _ _ _ _ _ allowed).1
    have missing : parts.first = 0 := by
      rw [← partsEq]
      simp only [argumentParts, argumentFirst, zero, skipAt, ite_true]
    omega

attribute [local irreducible] declarations

/-- A positive native argument branch supplies the exact incoming parser of
Read_Declarations. Its cells predate the optional text binding. -/
theorem fromHeader_readDeclarations (file : OriginalFile) (info : PackageBindings.Metadata)
    (s : State) (arguments : Bool)
    (present : (if arguments then argumentAt file.prefixBytes s.control else s.control).position ≠ 0) :
    fromHeader file info.stateSchema .empty {} info arguments s =
      readDeclarations file ⟨if arguments then argumentAt file.prefixBytes s.control else s.control, s.cells⟩ arguments info := by
  cases arguments with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at present ⊢
    exact ite_eq_right present
  | true =>
    simp only [↓reduceIte] at present ⊢
    obtain ⟨fallback, original⟩ := argument_sound _ _ present
    have selected := readArgument_iff.mpr original
    simp only [fromHeader, ite_eq_right (argumentInput original), ↓reduceIte, selected, readDeclarations]
    rfl

end Silver.ScalarFunctions.Initializers.MainPhysical
