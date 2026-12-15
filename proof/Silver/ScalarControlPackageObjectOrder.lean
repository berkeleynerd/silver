module

public import Silver.ScalarControlPackageLocalObject
public import Silver.ApplicationPackageFormalLocalScope

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageDeclarations ApplicationPackageObjectRows
open ApplicationPackageFrameLayout ApplicationPackageFormalStorage ApplicationPackageFrames
open Initializers Initializers.PackageObjectNative

private theorem integer_end {text p ctx bodies flow} (g : Grammar text IntegerOperand)
    (within : p ≤ text.length + 1) (live : (integerResult ctx bodies flow (g.read p)).after ≠ 0) :
    p < (integerResult ctx bodies flow (g.read p)).after := by
  cases parsed : g.read p with
  | none => rw [parsed] at live; exact False.elim (live rfl)
  | some x =>
    rw [parsed] at live
    dsimp only [integerResult] at live ⊢
    split at live
    · exact False.elim (live rfl)
    · rename_i count
      rw [ite_eq_right count]
      split at live
      · exact False.elim (live rfl)
      · exact (g.bounds within ((g.recognizes within).mp parsed)).1

private theorem operand_end {file : OriginalFile} {ctx catalog mask facts cells p}
    (within : p ≤ file.prefixBytes.length + 1) :
    let calls := CatalogOperands.calls file ctx catalog mask facts cells
    (calls.integer p).after ≠ 0 → p < (calls.integer p).after := by
  apply integer_end _ within

private theorem flag_end {file : OriginalFile} {ctx catalog facts cells p}
    (within : p ≤ file.prefixBytes.length + 1) :
    let calls := CatalogOperands.calls file ctx catalog ⟨0, 0⟩ facts cells
    (calls.boolean p).1.after ≠ 0 → p < (calls.boolean p).1.after := by
  let g := (reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ArrayBindings.InitializerCells.flow ctx f cells)
    (CatalogDeclarations.lookup catalog ctx.arrayTypes) (initializerLengths file.prefixBytes ctx)).condition .allElements
  have eq : ((CatalogOperands.calls file ctx catalog ⟨0, 0⟩ facts cells).boolean p).1.after =
      (match g.read facts p with | none => 0 | some r => r.original.after) := by
    change (match g.read facts p with
      | none => (invalidCondition facts, ScalarReadEffects.noReads)
      | some r => (r.result, ReadEffects.complete ⟨ctx, catalog, none⟩ (.boolean r.original.value.term) r.original.value.entries)).1.after = _
    cases g.read facts p <;> rfl
  dsimp only
  rw [eq]
  cases parsed : g.read facts p with
  | none => intro live; exact False.elim (live rfl)
  | some r =>
    intro _
    exact (g.bounds within ((g.recognizes within).mp parsed)).1

/-- The physical initializer reader advances past its start for either
component kind. Its grammar supplies the bound even on raw fitting spans. -/
private theorem parsed_end {file : OriginalFile} {reader cells s out}
    (text : s.text = file.prefixBytes) (localObject : s.localObject = true)
    (within : s.result.object.initFirst ≤ file.prefixBytes.length + 1)
    (parsed : let c := PackagePhysical.calls file reader cells
      (if s.result.object.mark.kind = .integer then scalarStep c s else booleanStep c s) = some out) :
    s.result.object.initFirst < out.result.object.initAfter := by
  let c := PackagePhysical.calls file reader cells
  let cat := {s.catalog with subtypes := s.result.object.frame.subtypeNames}
  let ctx := initializationContext s.result.object.frame s.first s.last
  let facts := booleanDeclarationFacts s.result.object.frame
  have selected : CatalogOperands.fileAt file s.text = file := ite_eq_left text
  split at parsed
  · let v := scalarValue c s
    have position : v.after = ((CatalogOperands.calls file ctx cat ⟨ctx.maskFirst, ctx.maskAfter⟩ facts cells).integer s.result.object.initFirst).after := by
      simp only [v, scalarValue, localObject, ↓reduceIte, c, PackagePhysical.calls, NativeInteger.initializer,
        CatalogOperands.integer, selected, ctx, facts, cat]
    dsimp only [scalarStep] at parsed
    split at parsed
    · contradiction
    · rename_i accepted
      cases parsed
      have live : v.after ≠ 0 := by
        intro dead
        simp only [Bool.or_eq_true, decide_eq_true_eq] at accepted
        exact accepted (.inl (.inl (.inl (.inl dead))))
      change s.result.object.initFirst < v.after
      rw [position]
      exact operand_end within (position ▸ live)
  · let v := booleanValue c s
    have position : v.1 = ((CatalogOperands.calls file ctx cat ⟨0, 0⟩ facts cells).boolean s.result.object.initFirst).1.after := by
      simp only [v, booleanValue, booleanFields, localObject, ↓reduceIte, c, PackagePhysical.calls, CatalogOperands.condition,
        selected, ctx, facts, cat]
    simp only [booleanStep, localObject, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at parsed
    split at parsed
    · contradiction
    · rename_i accepted
      cases parsed
      have live : v.1 ≠ 0 := by
        intro dead
        simp only [Bool.or_eq_true, decide_eq_true_eq] at accepted
        exact accepted (.inl dead)
      change s.result.object.initFirst < v.1
      rw [position]
      exact flag_end within (position ▸ live)

/-- Reconstruct the defining name, hidden rows and the closing cursor from
the same mixed declaration. Input formals survive hiding by source identity. -/
theorem local_storage {file : OriginalFile} {reader cells state info catalog}
    (bounded : state.position ≤ file.prefixBytes.length + 1)
    (live : (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object.frame.position ≠ 0) :
    let out := (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object
    let name : NameSpan := ⟨skipAt file.prefixBytes state.position, nameAfter file.prefixBytes (skipAt file.prefixBytes state.position)⟩
    let hidden := hideOuter file.prefixBytes state info name
    Appended hidden name out ∧ hidden.position ≠ 0 ∧ state.position ≤ name.first ∧ name.first < out.frame.position := by
  let c := PackagePhysical.calls file reader cells
  let name : NameSpan := ⟨skipAt file.prefixBytes state.position, nameAfter file.prefixBytes (skipAt file.prefixBytes state.position)⟩
  let hidden := hideOuter file.prefixBytes state info name
  obtain ⟨named, typed, value, first, second, parsed, done, _⟩ := PackageObjectNative.source live
  obtain ⟨_, _, namedFrame, present⟩ := name_local_frame rfl first
  have baseFrame : typed.result.object.frame = hidden := (type_frame second).trans namedFrame
  obtain ⟨text, _, localObject, _, start, stop⟩ := local_header reader rfl first second
  have span : (⟨typed.first, typed.last⟩ : NameSpan) = name := by rw [stop, start]
  have window := local_window reader rfl first second
  have advancing := parsed_end (file := file) text localObject window.2.2.2 parsed
  have ends := finish_window (s := value) rfl (done ▸ live)
  have marked := type_marked (name_named first) second
  have rows : Appended typed.result.object.frame ⟨typed.first, typed.last⟩ value.result.object := by
    split at parsed
    · rename_i kind; exact scalar_appended rfl marked kind parsed
    · have kind : typed.result.object.mark.kind = .boolean := by cases kind : typed.result.object.mark.kind <;> simp_all
      exact boolean_appended marked kind parsed
  have stored := finish_appended rows (done ▸ live)
  rw [baseFrame, span, done] at stored
  refine ⟨stored, ?_, skipAt_advances _ _ bounded (start ▸ Nat.ne_of_gt window.1), ?_⟩
  · rw [namedFrame] at present
    exact present
  · change (skipAt file.prefixBytes state.position) < _
    rw [← start, ← done]
    exact Nat.lt_trans window.2.1 (Nat.lt_trans window.2.2.1 (Nat.lt_trans advancing ends.1))

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
