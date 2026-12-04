module

public import Silver.ScalarInitializerPackageSuccessor

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Occurrence Occurrence.Mixed Compose Predicate PackageStored ApplicationPackageRoutineClosedFrames
open ApplicationPackageDeclarations

/-- Successful name hiding changes only scalar, Boolean, subtype and hiding
tables. The physical array environment, including its named types, is retained. -/
theorem hidden_arrays {text : Source} {frame : ParserState} {info : PackageBindings.Metadata}
    {name : PackageBindings.NameSpan}
    (accepted : (ApplicationPackageFrames.hideOuter text frame info name).position ≠ 0) :
    (ApplicationPackageFrames.hideOuter text frame info name).arrayNames = frame.arrayNames := by
  unfold ApplicationPackageFrames.hideOuter at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i allowed
    rw [ite_eq_right allowed]
    cases scalars : ApplicationPackageFrames.hideEntries
      (ApplicationPackageFrames.scalarMatches text name)
      (fun item => ApplicationPackageNames.outerDeclaration info ⟨item.first, item.after⟩) frame.scalarNames with
    | none => simp [scalars, invalidState] at accepted
    | some scalarRows =>
      cases booleans : ApplicationPackageFrames.hideEntries
        (ApplicationPackageFrames.booleanMatches text name)
        (fun item => ApplicationPackageNames.outerDeclaration info ⟨item.first, item.after⟩) frame.booleanNames with
      | none => simp [scalars, booleans, invalidState] at accepted
      | some booleanRows =>
        cases subtypes : ApplicationPackageFrames.hideEntries
          (ApplicationPackageFrames.subtypeMatches text name)
          (fun item => ApplicationPackageNames.outerDeclaration info ⟨item.first, item.after⟩) frame.subtypeNames.items with
        | none => simp [scalars, booleans, subtypes, invalidState] at accepted
        | some subtypeRows =>
          simp only [scalars, booleans, subtypes, Option.bind_some, pure, bind] at accepted ⊢
          split at accepted
          · rename_i checked
            rw [ite_eq_left checked]
          · exact False.elim (accepted rfl)

theorem local_arrays {calls : Calls} {text original info catalog named typed}
    (reader : BooleanElaboration.Native.Reader) (base : calls.base = modelObjectCalls reader)
    (first : nameStep calls (initial calls text original info true catalog) = some named)
    (second : typeStep calls named = some typed) :
    typed.result.object.frame.arrayNames = original.arrayNames := by
  have hidden := name_local_frame rfl first
  have same := (type_frame second).trans hidden.2.2.1
  have hide : calls.base.hideOuter = ApplicationPackageFrames.hideOuter := by rw [base]; rfl
  rw [hide] at same hidden
  have live := hidden.2.2.2
  rw [hidden.2.2.1] at live
  rw [same]
  exact hidden_arrays live

/-- These fields come from the two successful original header stages.
Neither the hidden frame nor the initializer is supplied by a semantic witness. -/
theorem local_header {calls : Calls} {text original info catalog named typed}
    (reader : BooleanElaboration.Native.Reader) (base : calls.base = modelObjectCalls reader)
    (first : nameStep calls (initial calls text original info true catalog) = some named)
    (second : typeStep calls named = some typed) :
    typed.text = text ∧ typed.info = info ∧ typed.localObject = true ∧ typed.catalog = catalog ∧
      typed.first = skipAt text original.position ∧ typed.last = nameAfter text typed.first := by
  have a := name_header first
  have b := type_header second
  have textA := congrArg Frame.text a
  have textB := congrArg Frame.text b
  have infoA := congrArg Frame.info a
  have infoB := congrArg Frame.info b
  have localA := congrArg Frame.localObject a
  have localB := congrArg Frame.localObject b
  have catalogA := congrArg Frame.catalog a
  have catalogB := congrArg Frame.catalog b
  have firstA := congrArg Frame.first a
  have firstB := congrArg Frame.first b
  have lastA := congrArg Frame.last a
  have lastB := congrArg Frame.last b
  change named.text = text at textA
  change typed.text = named.text at textB
  change named.info = info at infoA
  change typed.info = named.info at infoB
  change named.localObject = true at localA
  change typed.localObject = named.localObject at localB
  change named.catalog = catalog at catalogA
  change typed.catalog = named.catalog at catalogB
  change named.first = calls.base.skip text original.position at firstA
  change typed.first = named.first at firstB
  change named.last = calls.base.nameAfter text (calls.base.skip text original.position) at lastA
  change typed.last = named.last at lastB
  have firstEq := firstB.trans firstA
  have lastEq := lastB.trans lastA
  rw [base] at firstEq lastEq
  refine ⟨textB.trans textA, infoB.trans infoA, localB.trans localA, catalogB.trans catalogA, firstEq, ?_⟩
  rw [firstEq]
  exact lastEq

/-- The complete reached grammar domain is derived from the original
Hide_Outer guard and closed package tables, before reading an initializer. -/
theorem local_context {file : OriginalFile} {bound ctx before original info catalog named typed}
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (valid : file.Valid)
    (stored : Stored bound info ctx (initializationContext original 0 0) before)
    (tables : Tables original) (capacity : original.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (rows : RowsBefore original.position original)
    (first : nameStep (PackagePhysical.calls file reader cells)
      (initial (PackagePhysical.calls file reader cells) file.prefixBytes original info true catalog) = some named)
    (second : typeStep (PackagePhysical.calls file reader cells) named = some typed)
    (bodies : Bodies) :
    ReachedContext (file := file) (initializationContext typed.result.object.frame typed.first typed.last)
      (fun facts => ArrayBindings.InitializerCells.flow
        (initializationContext typed.result.object.frame typed.first typed.last) facts before.cells)
      bodies (initializerLengths file.prefixBytes (initializationContext typed.result.object.frame typed.first typed.last)) := by
  have domain := local_domains reader rfl tables capacity rows first second
  have saved := local_stored (s := initial (PackagePhysical.calls file reader cells)
    file.prefixBytes original info true catalog) stored rfl rfl first second
  apply saved.context bodies valid
  · change NamesBoundsValid typed.result.object.frame.names
    rw [domain.1.names]
    intro i item selected
    simp [Bindings.BindingEnvironment.get] at selected
  · exact domain.2.1
  · exact domain.2.2.1
  · rfl
  · change ∀ name ∈ typed.result.object.frame.names, name.staticLength ≤ maxSourceLength
    rw [domain.1.names]
    intro name member
    cases member

/-- A checked mixed operand consumes original source. These bounds hold
before the declaration semicolon is interpreted. -/
theorem scalar_cursor {text : Source} {calls : Calls} {s out : Frame} {caller : Caller}
    (g : Grammar text IntegerOperand) (bodies : Bodies) (flow : Flow)
    (empty : calls.base.empty = Integer.Interval.isEmpty)
    (included : calls.base.included = Integer.Interval.included)
    (observed : OperandReading.fields (scalarValue calls s) = NativeInteger.Operand.fromSource caller
      (checkInteger g caller bodies s.result.object.initFirst flow))
    (bounded : s.result.object.initFirst ≤ text.length + 1)
    (read : scalarStep calls s = some out) :
    s.result.object.initFirst < out.result.object.initAfter ∧ out.result.object.initAfter ≤ text.length + 1 := by
  obtain ⟨value, checked, _, _, _, _, after, _⟩ := scalar_checked empty included observed read
  obtain ⟨parsed, selected, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨bounds, _, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  rw [after]
  exact g.bounds bounded ((g.recognizes bounded).mp selected)

theorem boolean_cursor {text : Source} {calls : Calls} {s out : Frame} {caller : Caller}
    (g : Grammar text BooleanOperand) (bodies : Bodies) (flow : Flow)
    (observed : (booleanValue calls s).1 = NativeBoolean.cursor
      (checkBoolean g caller bodies s.result.object.initFirst flow))
    (bounded : s.result.object.initFirst ≤ text.length + 1)
    (read : booleanStep calls s = some out) :
    s.result.object.initFirst < out.result.object.initAfter ∧ out.result.object.initAfter ≤ text.length + 1 := by
  obtain ⟨value, checked, _, after⟩ := boolean_checked observed read
  obtain ⟨parsed, selected, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨flows, _, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  rw [after]
  exact g.bounds bounded ((g.recognizes bounded).mp selected)

end Silver.ScalarFunctions.Initializers.PackageObjectNative
