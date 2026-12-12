module

public import Silver.ScalarCallNativeRepresentation
public import Silver.ScalarCallRoutineCatalogNative
public import Silver.ApplicationPackageDeclarationsMetadataTypes

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.RoutineCatalogNative
open Compose Predicate ExpressionFunctions PackageBindings

private theorem localNamesTyped (first last : Nat) (name : Nat → NameSpan)
    (bounded : last ≤ FunctionBindings.maxFormals)
    (typed : ∀ slot, 0 < slot → slot ≤ last → (name slot).Typed) :
    Visibility.FormalNamesTyped ((indices first (if 0 < first ∧ first ≤ last then last - first + 1 else 0)).map name) := by
  rw [indices_eq]
  by_cases window : 0 < first ∧ first ≤ last
  · rw [ite_eq_left window]
    constructor
    · rw [List.length_map, List.length_range']
      omega
    · intro entry member
      obtain ⟨slot, present, rfl⟩ := List.mem_map.mp member
      obtain ⟨offset, inside, rfl⟩ := List.mem_range'.mp present
      exact typed _ (by omega) (by omega)
  · rw [ite_eq_right window]
    exact Visibility.FormalNamesTyped.empty

/-- Each selected local formal lies in the original function or procedure
parameter window. An absent or reversed window constructs the null array. -/
theorem local_formals_typed {text : Source} {frame : ParserState} (size : Expressions.ValidText text)
    (valid : Expressions.ValidState text frame) (procedure : Bool) :
    Visibility.FormalNamesTyped (localCatalogAt frame procedure).formals := by
  cases procedure
  · apply localNamesTyped _ _ _ valid.functions.2.1
    intro slot positive inside
    exact NameSpan.typed_of_valid size.2 (.inr (valid.functions.2.2.1 _
      (FunctionBindings.parameter_mem positive inside)).1)
  · apply localNamesTyped _ _ _ valid.procedures.2.1
    intro slot positive inside
    exact NameSpan.typed_of_valid size.2 (.inr (valid.procedures.2.2.1 _
      (ProcedureBindings.parameter_mem positive inside)).1)

theorem function_formals_typed {text : Source} {frame : ParserState} (size : Expressions.ValidText text)
    (valid : Expressions.ValidState text frame) : Visibility.FormalNamesTyped (localCatalog frame).formals :=
  local_function frame ▸ local_formals_typed size valid false

theorem procedure_formals_typed {text : Source} {frame : ParserState} (size : Expressions.ValidText text)
    (valid : Expressions.ValidState text frame) : Visibility.FormalNamesTyped (ProcedureBodyNative.closedCatalog frame).formals :=
  local_procedure frame ▸ local_formals_typed size valid true

/-- A package catalogue copies the routine's own discriminant and the
Body_Name field of each original parameter, including default cells. -/
theorem package_formals_typed (frame : ParserState) {info : Metadata} {item : Routine} (typed : info.Typed)
    (routine : item.Typed) (inAction : Bool) : Visibility.FormalNamesTyped (packageCatalogAt frame info item inAction).formals := by
  obtain ⟨_, _, _, _, _, _, _, _, _, count, _⟩ := routine
  refine ⟨?_, ?_⟩
  · change ((indices item.formalFirst item.count).map (fun slot => (info.parameterAt slot).bodyName)).length ≤ FunctionBindings.maxFormals
    rw [List.length_map, indices_eq, List.length_range', show FunctionBindings.maxFormals = maxFormals from rfl]
    exact count
  · intro name member
    obtain ⟨slot, _, rfl⟩ := List.mem_map.mp member
    exact (ApplicationPackageDeclarations.MetadataTypes.parameter_at typed slot).2.1

theorem header_formals_typed (h : PackageHeader) (typed : h.catalog.library.Typed) :
    Visibility.FormalNamesTyped h.catalog.formals :=
  package_header h ▸ package_formals_typed h.frame typed (ApplicationPackageDeclarations.MetadataTypes.routine_at typed h.index) h.inAction

end Silver.ScalarFunctions.Occurrence.Mixed.RoutineCatalogNative
