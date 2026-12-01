module

public import Silver.ScalarExpressionFunctionPackageTables

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.CatalogDeclarations
open ExpressionFunctions

/-- The checker consults the first formal and the signature at a resolved
source identity. Execution is supplied separately by the reached prefix. -/
def declarationBody (first : Nat) (signature : Signature) : Body :=
  ⟨first, signature, fun _ _ => none⟩

def lookup (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment) : Bodies
  | .localFunction 0 | .packageFunction 0 => none
  | .localFunction (i + 1) => catalog.locals.items[i]?.map fun item =>
      declarationBody item.formalFirst (Predicate.signatureModel catalog.locals item types)
  | .packageFunction (i + 1) =>
      if i < catalog.library.completed then
        catalog.library.routines[i]?.bind fun item => match item.signature catalog.library with
          | .function signature => some (declarationBody item.formalFirst signature)
          | .procedure _ => none
      else none

private theorem local_declaration {p : Prefix} {locals : FunctionBindings.Metadata}
    {types : ArrayBindings.TypeEnvironment}
    (firsts : p.locals.map Body.firstFormal = locals.items.map FunctionBindings.Signature.formalFirst)
    (signatures : p.locals.map Body.signature = Predicate.catalogSignatures locals types) (i : Nat) :
    (locals.items[i]?).map (fun item => (item.formalFirst, Predicate.signatureModel locals item types)) =
      (p.locals[i]?).map Body.declaration := by
  have slots := congrArg (fun l : List Nat => l[i]?) firsts
  have domains := congrArg (fun l : List Signature => l[i]?) signatures
  simp only [Predicate.catalogSignatures, List.getElem?_map] at slots domains
  cases parsed : locals.items[i]? <;> cases body : p.locals[i]? <;>
    simp [parsed, body, Body.declaration] at slots domains ⊢
  exact ⟨slots.symm, domains.symm⟩

private theorem package_declaration {p : Prefix} {info : PackageBindings.Metadata} (slots : p.PackageSlots info)
    (count : p.routines.length = info.completed) (within : info.completed ≤ info.routines.length) (globals : Frame) (i : Nat) :
    (if i < info.completed then (info.routines[i]?).bind fun item => match item.signature info with
      | .function signature => some (declarationBody item.formalFirst signature)
      | .procedure _ => none else none).map Body.declaration =
        ((p.routines[i]?.join).map (·.atFrame globals)).map Body.declaration := by
  cases parsed : p.routines[i]? with
  | none =>
    have bound := List.getElem?_eq_none_iff.mp parsed
    have outside : ¬ i < info.completed := Nat.not_lt.mpr (count ▸ bound)
    simp [outside]
  | some slot =>
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp parsed
    have visible : i < info.completed := count ▸ bound
    have present := Nat.lt_of_lt_of_le visible within
    rw [ite_eq_left visible]
    let item := info.routines[i]
    have native : info.routineAt (i + 1) = item := by
      simp [PackageBindings.Metadata.routineAt, List.getD_eq_getElem?_getD, present, item]
    have matched := slots i slot parsed
    rw [native] at matched
    rw [List.getElem?_eq_getElem present]
    change ((some item).bind _).map _ = _
    cases slot with
    | none =>
      change item.kind = .procedure at matched
      simp [PackageBindings.Routine.signature, matched]
    | some f =>
      obtain ⟨_, first, sig⟩ := matched
      simp [sig, first, declarationBody, Body.declaration, PackageFunction.atFrame]

/-- Both physical tables agree with the declarations used in a reached
execution. Future package bodies, absent indices and procedure slots are
excluded. Local signatures use the array types visible at this cursor. -/
theorem sameDeclarations (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment) (p : Prefix)
    (firsts : p.locals.map Body.firstFormal = catalog.locals.items.map FunctionBindings.Signature.formalFirst)
    (signatures : p.locals.map Body.signature = Predicate.catalogSignatures catalog.locals types)
    (slots : p.PackageSlots catalog.library) (count : p.routines.length = catalog.library.completed)
    (within : catalog.library.completed ≤ catalog.library.routines.length) (globals : Frame) :
    SameDeclarations (lookup catalog types) (p.bodies globals) := by
  intro id
  cases id with
  | localFunction i =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [lookup, Prefix.bodies, Option.map_map, Function.comp_def, declarationBody, Body.declaration] using
        local_declaration firsts signatures i
  | packageFunction i =>
    cases i with
    | zero => rfl
    | succ i => exact package_declaration slots count within globals i

end Silver.ScalarFunctions.Occurrence.CatalogDeclarations
