module

public import Silver.FunctionDeclarationRecordTypes
public import Silver.ScalarCallNativeRepresentation

@[expose] public section

namespace Silver.Predicate.Native
open Compose.FunctionDeclarationNative

/-- The Ada field types of Body_Context, including every retained entry of its
active tables. The two dynamic offsets are represented before Context.model
projects them to the argument-presence flag. -/
structure Context.Typed (c : Context) : Prop where
  contextFirst : 1 ≤ c.contextFirst ∧ c.contextFirst ≤ maxSourceLength + 1
  packageName : (⟨c.packageFirst, c.packageAfter⟩ : PackageBindings.NameSpan).Typed
  names : StringEnvironmentType c.names
  scalars : c.scalarNames.length ≤ ScalarExpression.maxBindings ∧ ∀ item ∈ c.scalarNames,
    ScalarBindingType item ∧ (⟨item.qualifierFirst, item.qualifierAfter⟩ : PackageBindings.NameSpan).Typed
  arrays : ArrayBindings.Native.MetadataType c.arrayTable
  booleans : c.booleanNames.length ≤ BooleanBindings.maxBindings ∧ ∀ item ∈ c.booleanNames,
    BooleanBindingType item ∧ (⟨item.qualifierFirst, item.qualifierAfter⟩ : PackageBindings.NameSpan).Typed
  mask : (⟨c.maskFirst, c.maskAfter⟩ : PackageBindings.NameSpan).Typed
  declarationCount : c.declarationCount ≤ ScalarExpression.maxBindings
  dynamic : (⟨c.dynamicFirst, c.dynamicAfter⟩ : PackageBindings.NameSpan).Typed

theorem Context.Typed.empty :
    Context.Typed { names := [], dynamicFirst := 0, dynamicAfter := 0 } := by
  constructor <;> simp [Context.arrayTable, StringEnvironmentType, ArrayBindings.Native.MetadataType,
    ArrayBindings.Native.TypesType, PackageBindings.NameSpan.Typed, maxSourceLength]

theorem ValidContext.typed {text : Source} {c : Context} (valid : ValidContext text c)
    (length : text.length ≤ maxSourceLength) : c.Typed := by
  have last := Nat.succ_le_succ length
  have named {first after : Nat} (span : Compose.Expressions.ValidName text first after) :
      (⟨first, after⟩ : PackageBindings.NameSpan).Typed :=
    PackageBindings.NameSpan.typed_of_valid length (.inr span)
  refine {
    contextFirst := ⟨valid.unit.1, Nat.le_trans valid.unit.2.1 last⟩
    packageName := PackageBindings.NameSpan.typed_of_valid length valid.unit.2.2
    names := ⟨valid.1.1, ?_⟩
    scalars := ⟨valid.2.2.1.1, ?_⟩
    arrays := ⟨⟨valid.arrays.1.1, ?_⟩, valid.arrays.2.1, ?_⟩
    booleans := ⟨valid.booleans.1, ?_⟩
    mask := PackageBindings.NameSpan.typed_of_valid length valid.mask
    declarationCount := Nat.le_trans valid.base.count valid.2.2.1.1
    dynamic := PackageBindings.NameSpan.typed_of_valid length valid.2.1 }
  · intro item member
    obtain ⟨span, valueFirst, capacity⟩ := valid.1.2 item member
    obtain ⟨index, within, atIndex⟩ := List.mem_iff_getElem.mp member
    have found : Bindings.BindingEnvironment.get c.names (index + 1) = some item := by
      simp only [Bindings.BindingEnvironment.get, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, List.getElem?_eq_getElem within, atIndex]
    have indices := valid.bounds (index + 1) item found
    exact ⟨(named span).1, (named span).2, Nat.le_trans valueFirst last, capacity, indices.1, indices.2.1⟩
  · intro item member
    obtain ⟨positive, ordered, after, bounds, declared, qualifier⟩ := valid.2.2.1.2 item member
    have span := named ⟨positive, ordered, after⟩
    exact ⟨⟨span.1, span.2, bounds, declared⟩, PackageBindings.NameSpan.typed_of_valid length qualifier⟩
  · intro item member
    obtain ⟨span, bounds⟩ := valid.arrays.1.2 item member
    exact ⟨(named span).1, (named span).2, bounds.1, bounds.2.2.1⟩
  · intro item member
    obtain ⟨span, data, _⟩ := valid.arrays.member_valid member
    exact ⟨(named span).1, (named span).2, ArrayBindings.validNativeBinding_type data⟩
  · intro item member
    obtain ⟨positive, ordered, after, qualifier⟩ := valid.booleans.2 item member
    exact ⟨named ⟨positive, ordered, after⟩, PackageBindings.NameSpan.typed_of_valid length qualifier⟩

end Silver.Predicate.Native
