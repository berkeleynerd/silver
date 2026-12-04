module

public import Silver.ScalarControlOrdinaryNative
public import Silver.ScalarArrayAssignmentOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Guard
open Predicate PackageBindings Compose ApplicationPackages ScalarReadEffects

abbrev Result := ConditionResult × ReadEffect

def branch (text : Source) (before : ApplicationScan) (raw : Result) : ApplicationScan :=
  let entered := before.withReadEffect (unionReads before.readEffect raw.2)
  {entered with scan := {before.scan with position := fixedAfter text raw.1.after "then" true, facts := raw.1.whenTrue}}

def negative (yes : ApplicationScan) (raw : Result) : ApplicationScan :=
  {yes with scan := {yes.scan with facts := raw.1.whenFalse}}

def projected (ctx : ParseContext) (catalog : Visibility.Catalog) (g : ConditionGrammar text)
    (before : ApplicationScan) : Result :=
  match g.read before.scan.facts before.scan.position with
  | none => (invalidCondition before.scan.facts, noReads)
  | some r => (r.result, Control.effects ctx catalog r)

theorem native_projection (file : OriginalFile) (ctx catalog static lengths) (before : ApplicationScan) :
    (NativeInput.callsAt file ctx catalog NativeInput.ordinary before.scan.facts
      (fun f => ctx.flow f) static lengths).boolean before.scan.position =
      projected ctx catalog ((reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) static lengths).condition .allElements) before := rfl

attribute [local irreducible] ReadEffects.complete Control.effects

/-- Both scanners call Read_Condition_Into at the actual post-keyword cursor.
The ordinary form checks the resulting THEN cursor against its pre-keyword
position. Even for that form, a successful THEN follows the whole guard. -/
theorem branch_original {file : OriginalFile} {ctx catalog static} {g : ConditionGrammar file.prefixBytes}
    {before : ApplicationScan} {raw : Result} (linked : raw = projected ctx catalog g before)
    (valid : g.Valid ctx (fun f => ctx.flow f) static) (started : file.first ≤ before.scan.position)
    (bounded : before.scan.position ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount before.scan.facts)
    (within : before.scan.facts.path.Bounded) (thenToken : (branch file.prefixBytes before raw).scan.position ≠ 0) :
    ∃ arm, Control.Original file ctx catalog (fun f => ctx.flow f) static before arm ∧
      arm.thenInput = branch file.prefixBytes before raw ∧ arm.condition.result = raw.1 ∧
      Control.effects ctx catalog arm.condition = raw.2 := by
  subst raw
  cases found : g.read before.scan.facts before.scan.position with
  | none =>
    simp only [projected, found, branch, invalidCondition] at thenToken
    exact False.elim (thenToken rfl)
  | some r =>
    simp only [projected, found] at thenToken ⊢
    have typed := valid started bounded compatible within ((g.recognizes bounded).mp found)
    have next := Expressions.model_fixed_advances file.prefixBytes r.original.after "then" true
      typed.bounded (by decide) thenToken
    exact ⟨⟨r, branch file.prefixBytes before (r.result, Control.effects ctx catalog r)⟩,
      ⟨typed, rfl, Nat.lt_trans typed.progress next⟩, rfl, rfl, rfl⟩

theorem keyword_domain {file : OriginalFile} {before : ApplicationScan} (keyword : String)
    (nonempty : keyword.toList ≠ []) (started : file.first ≤ before.scan.position)
    (bounded : before.scan.position ≤ file.prefixBytes.length + 1)
    (present : (Ordinary.token file.prefixBytes before (.word keyword)).scan.position ≠ 0) :
    let opened := Ordinary.token file.prefixBytes before (.word keyword)
    file.first ≤ opened.scan.position ∧ opened.scan.position ≤ file.prefixBytes.length + 1 ∧
      before.scan.position < opened.scan.position := by
  have length : 0 < keyword.toList.length := List.length_pos_iff.mpr nonempty
  have advanced := Expressions.model_fixed_advances file.prefixBytes before.scan.position keyword true bounded length present
  exact ⟨Nat.le_trans started (Nat.le_of_lt advanced), fixedAfter_result_bound _ _ keyword true length, advanced⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Guard
