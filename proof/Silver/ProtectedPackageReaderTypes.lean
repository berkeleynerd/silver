module

public import Silver.ProtectedPackageUnitTypes
public import Silver.ProtectedPackageReaders
public import Silver.ScalarControlApplicationFullWidths
public import Silver.ScalarExpressionFunctionPackageExpressionDomain

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- An accepted completion restores the incoming declaration frame and
advances only its cursor. Both final token readers are bounded on all inputs. -/
theorem run_frame {expression : RunExpression} {calls : Calls} {text : Source}
    (globals : ParserState) (frame : ReaderFrame text globals) (info : Metadata)
    (expressions : ∀ ctx position mark catalog, (expression text ctx position mark catalog).after ≤ text.length + 1)
    (tokens : ∀ position, calls.ordinary.primitives.takeToken text position (.symbol ";") ≤ text.length + 1)
    (accepted : (run expression calls text globals info).globals.position ≠ 0) :
    ReaderFrame text (run expression calls text globals info).globals := by
  obtain ⟨_, _, _, _, result, parsed, installed⟩ := accepted_arm accepted
  rw [installed]
  apply frame.at_position
  change result.value.following ≤ text.length + 1
  unfold arm at parsed
  split at parsed
  · unfold Completion.expression at parsed
    split at parsed
    · contradiction
    · obtain ⟨value, returned, same⟩ := Option.map_eq_some_iff.mp parsed
      cases same
      unfold expressionResult at returned
      split at returned
      · contradiction
      · cases returned
        exact expressions _ _ _ _
  · obtain ⟨_, _, _, _, _, _, _, ended⟩ := ordinary_source parsed
    obtain ⟨value, returned, same⟩ := Option.map_eq_some_iff.mp ended
    cases same
    obtain ⟨_, _, source⟩ := PackageNative.checkedEnding_source returned
    rw [source]
    exact tokens _

end Silver.Packages.ProtectedObjects.Completion

namespace Silver.Packages.ProtectedObjects.PackageReaders
open Compose Compose.Expressions Predicate ApplicationPackages ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers ExpressionFunctions PackageNative

private theorem expression_width (file : OriginalFile) (text : Source) (ctx : ParseContext)
    (position : Nat) (mark : FunctionTypeResult) (catalog : Visibility.Catalog) :
    let result := MainPhysical.expression file text ctx position mark catalog
    result.after ≤ text.length + 1 ∧ result.reads.stateReads.length = PackageBindings.maxStates ∧
      result.reads.directCallees.length = PackageBindings.maxRoutines := by
  by_cases same : text = file.prefixBytes
  · subst text
    exact expression_domain file ctx position mark catalog
  · have single : (OriginalFile.single text).prefixBytes = text := by simp [OriginalFile.prefixBytes]
    have selected : CatalogOperands.fileAt file text = .single text := ite_eq_right same
    have selectedSingle : CatalogOperands.fileAt (.single text) text = .single text := ite_eq_left single.symm
    have native := expression_domain (.single text) ctx position mark catalog
    rw [single] at native
    have equal : MainPhysical.expression file text ctx position mark catalog =
        MainPhysical.expression (.single text) text ctx position mark catalog := by
      unfold MainPhysical.expression
      rw [selected, selectedSingle]
    dsimp only
    rw [equal]
    exact native

/-- Concrete completion typing on every represented incoming metadata table.
The full recursive wrapper supplies all mask widths without an ordinary-only
catalogue premise or a successful-body premise. -/
theorem completion_domain (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) {text : Source} (valid : ValidText text) :
    BodyFrame.CompletionDomain (completion file length reader cells base) text := by
  intro frame info framed typed positive
  have cursor : ∀ ctx position mark catalog,
      (MainPhysical.expression file text ctx position mark catalog).after ≤ text.length + 1 :=
    fun ctx position mark catalog => (expression_width file text ctx position mark catalog).1
  have tokens : ∀ position,
      (completionCalls file length reader cells base).ordinary.primitives.takeToken text position (.symbol ";") ≤ text.length + 1 :=
    fun position => fixedAfter_result_bound text position ";" false (by decide)
  refine ⟨Completion.run_frame frame framed info cursor tokens positive, ?_⟩
  apply Completion.run_typed valid frame framed info typed
  · intro ctx position mark catalog
    have all := expression_width file text ctx position mark catalog
    exact ⟨Nat.le_trans all.1 (Nat.add_le_add_right valid.2 1), all.2⟩
  · intro position
    exact Nat.le_trans (tokens position) (Nat.add_le_add_right valid.2 1)
  · intro ctx before stop required catalog procedures width
    exact ControlNative.Application.fullScan_width _ _ width

/-- The actual current package reader preserves native metadata types across
its protected body and complete ordinary suffix. The incoming initialized
private-state table may be nonempty and is retained by the history theorem. -/
theorem readUnit_typed (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) (ambient : ApplicationNative.Locals) (text : Source)
    (exports : ParserState) (info : PackageBindings.Metadata)
    (valid : ValidText text) (framed : ReaderFrame text exports) (typed : info.Typed)
    (accepted : (readUnit file length reader cells base ambient text exports info).accepted = true) :
    (readUnit file length reader cells base ambient text exports info).info.Typed := by
  apply PackageUnit.read_typed (unitCalls file length reader cells base) (MainPhysical.expression file)
    (completionCalls file length reader cells base) (MainPhysical.Application.unitLocals ambient text exports info)
  · exact valid
  · intro state started
    exact unitReaders_entry_domain reader _ valid exports framed info typed started
  · exact PackageUnit.original_objects reader _ valid
  · exact completion_domain file length reader cells base valid
  · exact accepted

end Silver.Packages.ProtectedObjects.PackageReaders
end
