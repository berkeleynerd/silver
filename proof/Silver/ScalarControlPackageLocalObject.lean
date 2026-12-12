module

public import Silver.ScalarControlPackageOutputSource
public import Silver.ApplicationPackageDeclarationsObjectFrameValidity

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageDeclarations ApplicationPackageFrames
open ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows ApplicationPackageNames Initializers Initializers.PackageObjectNative

/-- A local object keeps the parser in its declared domain and retains the
meaning of private-state names even when its own declaration hides a row. -/
structure ObjectFields (text : Source) (info : Metadata) (state : ParserState) : Prop where
  reader : ReaderFrame text state
  closed : Closed state
  fields : ScalarStateFields info.states state.scalarNames

private theorem ObjectFields.hidden {text info state name} (prior : ObjectFields text info state)
    (present : (hideOuter text state info name).position ≠ 0) : ObjectFields text info (hideOuter text state info name) :=
  ⟨prior.reader.hide_outer info name present, (hideOuter_retains present).closed prior.closed,
    fun row member => prior.fields row ((ApplicationPackageFrames.Native.hideOuter_rows present).1.subset member)⟩

private theorem ObjectFields.position {text info state pos} (prior : ObjectFields text info state)
    (cursor : ValidCursor text pos) : ObjectFields text info {state with position := pos} :=
  ⟨prior.reader.at_position cursor, ⟨⟨prior.closed.dynamicFirst, prior.closed.names, prior.closed.arrayNames⟩, prior.closed.pure⟩, prior.fields⟩

private theorem local_type_domain {calls : PackageObjectNative.Calls} {s out : PackageObjectNative.Frame}
    (reader : BooleanElaboration.Native.Reader) (original : calls.base = modelObjectCalls reader)
    (framed : ReaderFrame s.text s.result.object.frame)
    (cursor : ValidCursor s.text (if s.constantEnd = 0 then s.colonEnd else s.constantEnd))
    (read : typeStep calls s = some out) : out.constraint.bounds.Bounded := by
  let pos := if s.constantEnd = 0 then s.colonEnd else s.constantEnd
  let mark := packageTypeAt s.text s.result.object.frame s.info pos
  let range := if mark.kind = .integer then scalarConstraintAt s.text mark.after s.result.object.frame.scalarNames mark.bounds
    else (⟨mark.after, mark.bounds⟩ : ScalarConstraintResult)
  simp only [typeStep, original, modelObjectCalls] at read
  change (if mark.after = 0 then none else
    if skipAt s.text (fixedAfter s.text range.after ":=" false) = 0 then none else
      some {s with constraint := range, result := ⟨{s.result.object with
        constantObject := decide (s.constantEnd ≠ 0), mark := {mark with bounds := range.bounds},
        initFirst := skipAt s.text (fixedAfter s.text range.after ":=" false)}, s.result.reads⟩}) = some out at read
  split at read
  · contradiction
  · rename_i found
    have domain := (package_type_domain s.text s.result.object.frame s.info pos framed cursor).resolve_left found
    split at read
    · contradiction
    · cases read
      change range.bounds.Bounded
      unfold range
      split
      · exact scalarConstraintAt_bounded_all _ _ _ domain.cursor domain.bounded
      · exact domain.bounded

private theorem interval_domain {actual domain : Integer.Interval} (allowed : domain.Bounded)
    (live : actual.isEmpty = false) (within : actual.included domain = true) :
    actual.Bounded ∧ domain.lower ≤ actual.lower ∧ actual.upper ≤ domain.upper := by
  simp only [Integer.Interval.included, live, Bool.false_or, decide_eq_true_eq] at within
  have ordered : actual.lower ≤ actual.upper := by simpa [Integer.Interval.isEmpty] using live
  exact ⟨⟨⟨Int.le_trans allowed.1.1 within.1, Int.le_trans ordered (Int.le_trans within.2 allowed.2.2)⟩,
    ⟨Int.le_trans (Int.le_trans allowed.1.1 within.1) ordered, Int.le_trans within.2 allowed.2.2⟩⟩, within⟩

attribute [local irreducible] scalarValue booleanValue

private theorem scalar_domain {calls : PackageObjectNative.Calls} {s out : PackageObjectNative.Frame} {info}
    (reader : BooleanElaboration.Native.Reader) (base : calls.base = modelObjectCalls reader)
    (size : ValidText s.text) (prior : ObjectFields s.text info s.result.object.frame)
    (name : ValidName s.text s.first s.last) (earlier : ∀ state ∈ info.states, state.name.first < s.first)
    (declared : s.constraint.bounds.Bounded) (read : scalarStep calls s = some out) :
    ObjectFields s.text info out.result.object.frame := by
  let value := scalarValue calls s
  let item : ScalarExpression.Binding := ⟨s.first, s.last, value.bounds, decide (s.constantEnd ≠ 0) && value.isStatic,
    s.constraint.bounds, decide (s.constantEnd = 0), 0, 0⟩
  dsimp only [scalarStep] at read
  split at read
  · contradiction
  · rename_i guard
    have empty : calls.base.empty = Integer.Interval.isEmpty := by rw [base]; rfl
    have included : calls.base.included = Integer.Interval.included := by
      rw [base]
      funext a b
      exact ApplicationPackageCalls.includedCheck_model a b
    rw [empty, included] at guard
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at guard
    have live : value.bounds.isEmpty = false := Bool.eq_false_iff.mpr (fun bad => guard (.inl (.inl (.inl (.inr bad)))))
    have inside : value.bounds.included s.constraint.bounds = true :=
      Bool.eq_true_of_ne_false (fun bad => guard (.inl (.inl (.inr bad))))
    have bounds := interval_domain declared live inside
    have spare := Nat.lt_of_le_of_ne prior.reader.typed.scalarCount (fun full => guard (.inr full))
    have append : calls.base.appendScalar = fun names row => names ++ [row] := by rw [base]; rfl
    rw [append] at read
    cases read
    have typed := ((prior.reader.specification_base size).with_callees
      (unionCallees s.original.directCallees value.reads.directCallees)).append_scalar item spare bounds.1 declared
    refine ⟨⟨typed.typed, object_state_scalar prior.reader.valid _ _ name _ _ live bounds.2.1 bounds.2.2 _ _⟩,
      ⟨⟨prior.closed.dynamicFirst, prior.closed.names, prior.closed.arrayNames⟩, prior.closed.pure⟩, ?_⟩
    intro row member state existing same
    rcases List.mem_append.mp member with old | added
    · exact prior.fields row old state existing same
    · cases List.mem_singleton.mp added
      exact False.elim (Nat.ne_of_lt (earlier state existing) same.symm)

private theorem boolean_domain {calls : PackageObjectNative.Calls} {s out : PackageObjectNative.Frame} {info}
    (size : ValidText s.text) (prior : ObjectFields s.text info s.result.object.frame)
    (name : ValidName s.text s.first s.last) (localObject : s.localObject = true)
    (read : booleanStep calls s = some out) : ObjectFields s.text info out.result.object.frame := by
  simp only [booleanStep, localObject, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at read
  split at read
  · contradiction
  · rename_i guard
    have spare := Nat.lt_of_le_of_ne prior.reader.typed.booleanCount (fun full => guard (by simp only [full, decide_true, Bool.or_true]))
    cases read
    exact ⟨⟨(((prior.reader.specification_base size).with_callees
      (booleanFields calls s).2.2).append_boolean _ spare).typed, object_state_boolean prior.reader.valid _ _ name _ _ _⟩,
      ⟨⟨prior.closed.dynamicFirst, prior.closed.names, prior.closed.arrayNames⟩, prior.closed.pure⟩, prior.fields⟩

private theorem finish_domain {calls : PackageObjectNative.Calls} {s : PackageObjectNative.Frame} {info}
    (take : calls.base.take = tokenAfter) (prior : ObjectFields s.text info s.result.object.frame)
    (live : (finish calls s).object.frame.position ≠ 0) : ObjectFields s.text info (finish calls s).object.frame := by
  dsimp only [finish] at live ⊢
  split at live
  · exact False.elim (live rfl)
  · rename_i moves
    rw [ite_eq_right moves, take]
    exact prior.position (fixedAfter_result_bound _ _ ";" false (by decide))

/-- Each successful physical Package_Object_At local transition preserves
the subtype and Valid_State domain up to its actual semicolon. The declared
name is strictly later than every previously installed private state. -/
theorem local_object_domain {file : OriginalFile} {reader cells state info catalog}
    (size : ValidText file.prefixBytes) (prior : ObjectFields file.prefixBytes info state)
    (earlier : ∀ row ∈ info.states, row.name.first < state.position)
    (live : (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object.frame.position ≠ 0) :
    ObjectFields file.prefixBytes info
      (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object.frame := by
  let c := PackagePhysical.calls file reader cells
  let text := file.prefixBytes
  obtain ⟨named, typed, value, first, second, initialized, done, _⟩ := PackageObjectNative.source live
  have firstStage := name_header first
  have namedText : named.text = text := congrArg PackageObjectNative.Frame.text firstStage
  have colon : named.colonEnd = fixedAfter text (nameAfter text (skipAt text state.position)) ":" false :=
    congrArg PackageObjectNative.Frame.colonEnd firstStage
  have constant : named.constantEnd = fixedAfter text named.colonEnd "constant" true := by
    rw [colon]
    exact congrArg PackageObjectNative.Frame.constantEnd firstStage
  let name : NameSpan := ⟨skipAt text state.position, nameAfter text (skipAt text state.position)⟩
  have hidden := name_local_frame rfl first
  have equal : named.result.object.frame = hideOuter text state info name := hidden.2.2.1
  have present := hidden.2.2.2
  rw [equal] at present
  have original := prior.hidden present
  have namedFields : ObjectFields named.text info named.result.object.frame := by rw [namedText, equal]; exact original
  have cursor : ValidCursor named.text (if named.constantEnd = 0 then named.colonEnd else named.constantEnd) := by
    rw [namedText, constant, colon]
    split
    · exact fixedAfter_result_bound _ _ ":" false (by decide)
    · exact fixedAfter_result_bound _ _ "constant" true (by decide)
  have range := local_type_domain reader rfl namedFields.reader cursor second
  obtain ⟨textEq, _, inRoutine, _, atName, _⟩ := local_header reader rfl first second
  have typedFields : ObjectFields typed.text info typed.result.object.frame := by
    rw [textEq, type_frame second, equal]
    exact original
  have window := local_window reader rfl first second
  have span : ValidName typed.text typed.first typed.last := by
    rw [textEq]
    exact ⟨window.1, window.2.1, Nat.le_trans (Nat.le_of_lt window.2.2.1) window.2.2.2⟩
  have priorRows : ∀ row ∈ info.states, row.name.first < typed.first := by
    have forward := skipAt_advances text state.position prior.reader.cursor (atName ▸ Nat.ne_of_gt window.1)
    exact fun row mem => Nat.lt_of_lt_of_le (earlier row mem) (atName ▸ forward)
  have reached : ObjectFields typed.text info value.result.object.frame ∧ value.text = typed.text := by
    split at initialized
    · have same := congrArg PackageObjectNative.Frame.text (scalar_header initialized)
      exact ⟨scalar_domain reader rfl (textEq ▸ size) typedFields span priorRows range initialized, same⟩
    · have same := congrArg PackageObjectNative.Frame.text (boolean_header initialized)
      exact ⟨boolean_domain (textEq ▸ size) typedFields span inRoutine initialized, same⟩
  have final := finish_domain (calls := c) rfl (reached.2 ▸ reached.1) (done ▸ live)
  rw [reached.2, textEq, done] at final
  exact final

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
