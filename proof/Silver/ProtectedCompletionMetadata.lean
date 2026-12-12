module

public import Silver.ProtectedCompletionTables
public import Silver.ApplicationPackageDeclarationsSignatureMetadataTypes

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- The native widths include the complete callee field as well as both
state masks. Acquisition is a Boolean and needs no extra subtype premise. -/
def ScanWidth (scan : ApplicationScan) : Prop :=
  scan.reads.length = maxStates ∧ scan.writes.length = maxStates ∧
    scan.directCallees.length = maxRoutines

def Result.Typed (result : Result) : Prop :=
  result.value.following ≤ maxSourceLength + 1 ∧
    result.value.reads.length = maxStates ∧ result.value.writes.length = maxStates ∧
    result.value.directCallees.length = maxRoutines

theorem Result.routine_typed {result : Result} {h : PackageHeader}
    (item : h.item.Typed) (typed : result.Typed) : (result.routine h).Typed := by
  rcases item with ⟨specName, bodyName, specResult, bodyResult, specFirst, specAfter,
    bodyFirst, _, formalFirst, count, bounds, identity, _, _, _⟩
  exact ⟨specName, bodyName, specResult, bodyResult, specFirst, specAfter,
    bodyFirst, typed.1, formalFirst, count, bounds, identity, typed.2⟩

/-- Installation keeps the full protected metadata suffix and updates only
the selected routine, completion ordinal and direct runtime-use inventory. -/
theorem Result.install_typed {result : Result} {h : PackageHeader} (globals : ParserState)
    (metadata : h.signature.info.Typed) (index : h.index ≤ maxRoutines)
    (typed : result.Typed) : (result.install h globals).info.Typed := by
  have item := result.routine_typed (MetadataTypes.routine_at metadata h.index) typed
  let uses := match result.value.runtimeEffects with
    | none => h.signature.info.directUses
    | some effects => h.signature.info.directUses.union effects.directUses
  have updated : ({h.signature.info with directUses := uses} : Metadata).Typed := metadata
  have stored := MetadataTypes.set_routine updated (h.index - 1) (result.routine h) item
  rcases stored with ⟨name, bodyName, units, exports, states, routines, _, parameters,
    exportTypes, stateTypes, routineTypes, parameterTypes, protectedTypes⟩
  exact ⟨name, bodyName, units, exports, states, routines, index, parameters,
    exportTypes, stateTypes, routineTypes, parameterTypes, protectedTypes⟩

theorem locals_width {calls : OrdinaryCalls} {text h catalog before after}
    (width : before.reads.length = maxStates)
    (parsed : enteredLocals calls text h catalog before = some after) :
    after.reads.length = maxStates := by
  rw [enteredLocals] at parsed
  dsimp only at parsed
  split at parsed
  · cases parsed; exact width
  · split at parsed
    · contradiction
    · split at parsed
      · exact locals_width (by simp only [stateUnion, List.length_map, List.length_range]) parsed
      · contradiction
termination_by maxSourceLength + 1 - before.frame.position
decreasing_by
  rename_i advances
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le advances (calls.object text before.frame h.signature.info true catalog).cursor) advances

theorem output_width {calls : Calls} {text catalog formal before after}
    (width : before.reads.length = maxStates)
    (parsed : outputState calls text catalog formal before = some after) :
    after.reads.length = maxStates := by
  unfold outputState at parsed
  dsimp only at parsed
  split at parsed
  · cases parsed; exact width
  · split at parsed
    · contradiction
    · split at parsed
      · contradiction
      · obtain ⟨value, _, rest⟩ := Option.bind_eq_some_iff.mp parsed
        split at rest
        · contradiction
        · cases rest
          simp only [stateUnion, List.length_map, List.length_range]

theorem outputs_width {calls : Calls} {text h catalog before after}
    (width : before.reads.length = maxStates)
    (parsed : installOutputs calls text h catalog before = some after) :
    after.reads.length = maxStates := by
  unfold installOutputs at parsed
  split at parsed
  · cases parsed; exact width
  · obtain ⟨initialized, folded, rest⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨frame, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    cases stored
    have fold_width (indices : List Nat) (state result : InitializationFrame)
        (sized : state.reads.length = maxStates)
        (done : indices.foldlM (fun state i => outputState calls text catalog (h.signature.info.parameterAt i) state) state = some result) :
        result.reads.length = maxStates := by
      induction indices generalizing state with
      | nil => cases done; exact sized
      | cons index rest ih =>
        obtain ⟨next, parsed, following⟩ := Option.bind_eq_some_iff.mp done
        exact ih next (output_width sized parsed) following
    exact fold_width (formalIndices h.item) before initialized width folded

theorem input_width {calls : Calls} {h : PackageHeader} {state : InitializationFrame}
    (width : state.reads.length = maxStates) : ScanWidth (input calls h state) := by
  exact ⟨width, by simp [input, emptyStateSet], by simp [input, unionCallees]⟩

theorem return_width {calls : Calls} {text h ctx before after}
    (width : ScanWidth before) (parsed : checkedReturn calls text h ctx before = some after) :
    ScanWidth after := by
  unfold checkedReturn at parsed
  dsimp only at parsed
  split at parsed
  · contradiction
  · split at parsed
    · split at parsed
      · contradiction
      · cases parsed
        exact ⟨by simp [stateUnion], width.2.1, by simp [unionCallees]⟩
    · cases parsed; exact width

theorem ending_typed {calls : Calls} {text globals h scanned result}
    (tokens : ∀ position, calls.ordinary.primitives.takeToken text position (.symbol ";") ≤ maxSourceLength + 1)
    (width : ScanWidth scanned) (parsed : checkedEnding calls text globals h scanned = some result) :
    result.Typed := by
  obtain ⟨arm, accepted, stored⟩ := Option.map_eq_some_iff.mp parsed
  cases stored
  obtain ⟨_, _, source⟩ := PackageNative.checkedEnding_source accepted
  rw [source]
  exact ⟨tokens _, width⟩

/-- The complete ordinary branch carries the native mask widths through its
local-object loop, both output passes, body, return and installed footer. -/
theorem ordinary_typed {calls : Calls} {text globals h result}
    (tokens : ∀ position, calls.ordinary.primitives.takeToken text position (.symbol ";") ≤ maxSourceLength + 1)
    (tail : ∀ ctx before stop required catalog procedures,
      ScanWidth before → ScanWidth (calls.ordinary.tail text ctx before stop required catalog procedures))
    (parsed : ordinary calls text globals h = some result) : result.Typed := by
  obtain ⟨locals, ready, returned, declared, outputs, _, returns, ending⟩ := ordinary_source parsed
  have localWidth := locals_width (by simp [emptyStateSet]) declared
  have readyWidth := outputs_width (show (begun calls.ordinary text locals).reads.length = maxStates from localWidth) outputs
  have bodyWidth : ScanWidth (bodyScan calls text h ready) :=
    tail _ _ _ _ _ _ (input_width (calls := calls) (h := h) readyWidth)
  exact ending_typed tokens (return_width bodyWidth returns) ending

/-- Every branch, including a partially written signature followed by
rejection, returns metadata in the native subtype. Callback contracts cover
their full domains and are discharged separately by the physical readers. -/
theorem run_typed {expression : RunExpression} {calls : Calls} {text : Source}
    (valid : ValidText text) (globals : ParserState) (frame : ReaderFrame text globals)
    (info : Metadata) (metadata : info.Typed)
    (expressions : ∀ ctx position mark catalog,
      let result := expression text ctx position mark catalog
      result.after ≤ maxSourceLength + 1 ∧ result.reads.stateReads.length = maxStates ∧
        result.reads.directCallees.length = maxRoutines)
    (tokens : ∀ position, calls.ordinary.primitives.takeToken text position (.symbol ";") ≤ maxSourceLength + 1)
    (tail : ∀ ctx before stop required catalog procedures,
      ScanWidth before → ScanWidth (calls.ordinary.tail text ctx before stop required catalog procedures)) :
    (run expression calls text globals info).info.Typed := by
  have signature := readSignature_completion_typed valid globals frame info metadata
  unfold run
  dsimp only
  split
  · exact metadata
  · rename_i room
    split
    · exact signature
    · split
      · exact signature
      · split
        · exact signature
        · split
          · exact signature
          · rename_i result parsed
            apply result.install_typed globals signature
            · have capacity := metadata.2.2.2.2.2.1
              change info.completed + 1 ≤ maxRoutines
              omega
            · unfold arm at parsed
              split at parsed
              · unfold Completion.expression at parsed
                split at parsed
                · contradiction
                · obtain ⟨value, accepted, stored⟩ := Option.map_eq_some_iff.mp parsed
                  cases stored
                  unfold expressionResult at accepted
                  split at accepted
                  · contradiction
                  · cases accepted
                    have sized := expressions (packageHeader text globals info).context
                      (packageHeader text globals info).frame.position (mark (packageHeader text globals info))
                      (packageHeader text globals info).catalog
                    exact ⟨sized.1, sized.2.1, by simp [emptyStateSet], sized.2.2⟩
              · exact ordinary_typed tokens tail parsed

end Silver.Packages.ProtectedObjects.Completion
