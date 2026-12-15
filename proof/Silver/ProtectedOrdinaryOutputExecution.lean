module

public import Silver.ProtectedOrdinaryOutputSequence
public import Silver.ProtectedGetterAssignment
public import Silver.ScalarControlPackageOutputAssignments

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinaryOutputs
open Compose Predicate Packages PackageBindings ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageFormalStorage ApplicationPackageObjectRows
open ApplicationPackageInitializers ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative Initializers
open ScalarFunctions.Occurrence.Mixed.ControlNative

private theorem initial_bounded (ctx : ParseContext) : (initial ctx).path.Bounded := by
  change (initialFacts ctx.hasArguments).Bounded
  cases ctx.hasArguments
  · exact Nat.zero_le _
  · exact PathFacts.Context.initial_bounded (Nat.le_refl _)

private theorem input_checked {file ctx catalog static formal p value}
    (readers : Statements.ReaderFacts file ctx catalog static (initializerLengths file.prefixBytes ctx))
    (arrays : ctx.ArraysReady file.prefixBytes)
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (source : (inputs file ctx catalog static (initial ctx)).At formal p value) :
    PayloadFacts file (callerAt ctx) p value ∧
      value.value.term.check (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) value.value.nested static)
        (ctx.flow (initial ctx)) (formalType formal ctx.arrayTypes) = true := by
  have read := ((inputs file ctx catalog static (initial ctx)).recognizes formal p value bounded).mpr source
  have checked := NativeInput.readAt_checked (policy := NativeInput.ordinary) readers.readers started bounded
    (ScalarMetadata.initial_compatible ..) (initial_bounded ctx) arrays readers.body read
  exact ⟨checked.1, checked.2.1⟩

private theorem input_shape {file ctx catalog static facts formal p value}
    (empty : ctx.arrayNames = [])
    (source : (inputs file ctx catalog static facts).At formal p value) : PackageShape.Input value.value := by
  let r := reachedSource file ctx catalog NativeInput.ordinary.mask ctx.flow static (initializerLengths file.prefixBytes ctx)
  have children : PackageReaderShapes.ReadersShape r := PackageReaderShapes.source empty (PackageReaderShapes.lengths _ _)
  exact PackageReaderShapes.inputs empty (children.integer _ _) (children.condition _) source

private theorem getter_shape {file ctx catalog static facts p kind call}
    (empty : ctx.arrayNames = [])
    (source : Getter.At file ctx catalog (inputs file ctx catalog static facts) p kind call) :
    PackageShape.Input (call.materialize file p kind) := by
  have args (a : WrittenInput ReadExpression) (member : a ∈ call.args.written) : PackageShape.Input a.input.value :=
    input_shape empty (source.payloads a member)
  refine ⟨?_, ?_⟩
  · cases kind <;> exact True.intro
  · change PackageShape.Entries (call.entry file p kind ReadExpression.term :: call.nested)
    intro entry member written belongs
    rcases List.mem_cons.mp member with rfl | nested
    · obtain ⟨a, present, rfl⟩ := List.mem_map.mp belongs
      exact (args a present).1
    · obtain ⟨a, present, earlier⟩ := List.mem_flatMap.mp nested
      exact (args a present).2 entry earlier written belongs

/-- The selected getter has already checked its full declared result. The
actual Output_Value guard supplies the destination interval conversion. -/
private theorem getter_input_checked {file : OriginalFile} {ctx : ParseContext} {catalog : Visibility.Catalog}
    {p : Nat} {formal : Formal} {call : WrittenCall ReadExpression} {static : Bodies}
    (result : (sourceSignature catalog call.header.callee).resultKind = formal.kind)
    (bounded : (sourceSignature catalog call.header.callee).resultBounds.Bounded)
    (allowed : ¬(formal.kind = .integer ∧
      ((sourceSignature catalog call.header.callee).resultBounds.isEmpty = true ∨
        (sourceSignature catalog call.header.callee).resultBounds.included formal.bounds ≠ true)))
    (checked : checkAt (expressionActualOps (callerAt ctx)) (call.materialize file p formal.kind).nested static
      (ctx.flow (initial ctx)) (call.entry file p formal.kind ReadExpression.term).key =
        some (resultType (sourceSignature catalog call.header.callee))) :
    (call.materialize file p formal.kind).term.check (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) (call.materialize file p formal.kind).nested static)
      (ctx.flow (initial ctx)) (formalType (procedurePrefixFormal (PackageBody.outputFormal formal)) ctx.arrayTypes) = true := by
  have nonempty (integer : formal.kind = .integer) :
      (sourceSignature catalog call.header.callee).resultBounds.isEmpty = false :=
    Bool.eq_false_iff.mpr (fun empty => allowed ⟨integer, Or.inl empty⟩)
  have rhs := Getter.assignmentRhs_checked (facts := initial ctx) result bounded nonempty checked
  cases kind : formal.kind with
  | integer =>
    have included : (sourceSignature catalog call.header.callee).resultBounds.included formal.bounds = true :=
      Classical.not_not.mp (fun absent => allowed ⟨kind, Or.inr absent⟩)
    have domain : formalType (procedurePrefixFormal (PackageBody.outputFormal formal)) ctx.arrayTypes =
        .integer formal.bounds := by
      change (match formal.kind with | .integer => ScalarType.integer formal.bounds | .boolean => .boolean) = _
      rw [kind]
    rw [domain]
    rw [kind] at rhs
    change decide ((IntegerOperand.call (call.entry file p .integer ReadExpression.term).key).infer
      (checkAt (expressionActualOps (callerAt ctx)) (call.materialize file p .integer).nested static)
      (ctx.flow (initial ctx)) = some (sourceSignature catalog call.header.callee).resultBounds) = true at rhs
    change ((IntegerOperand.call (call.entry file p .integer ReadExpression.term).key).infer
      (checkAt (expressionActualOps (callerAt ctx)) (call.materialize file p .integer).nested static)
      (ctx.flow (initial ctx))).any (fun bounds => !bounds.isEmpty && bounds.included formal.bounds) = true
    rw [of_decide_eq_true rhs]
    simp only [Option.any_some, nonempty kind, Bool.not_false, included, Bool.true_and]
  | boolean =>
    have domain : formalType (procedurePrefixFormal (PackageBody.outputFormal formal)) ctx.arrayTypes = .boolean := by
      change (match formal.kind with | .integer => ScalarType.integer formal.bounds | .boolean => .boolean) = _
      rw [kind]
    rw [domain]
    rw [kind] at rhs
    exact rhs

theorem ValueAt.checked {file ctx catalog static p formal value acquired}
    (source : ValueAt file ctx catalog static (initial ctx) p formal value acquired)
    (valid : file.Valid) (typed : catalog.library.Typed)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (same : SameDeclarations (CatalogDeclarations.lookup catalog ctx.arrayTypes) static)
    (readers : Statements.ReaderFacts file ctx catalog static (initializerLengths file.prefixBytes ctx))
    (arrays : ctx.ArraysReady file.prefixBytes) (empty : ctx.arrayNames = [])
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) :
    PayloadFacts file (callerAt ctx) p value ∧
      value.value.term.check (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) value.value.nested static)
        (ctx.flow (initial ctx)) (formalType (procedurePrefixFormal (PackageBody.outputFormal formal)) ctx.arrayTypes) = true ∧
      discharged (NativeInput.obligations value (callerAt ctx) static (ctx.flow (initial ctx))
        (formalType (procedurePrefixFormal (PackageBody.outputFormal formal)) ctx.arrayTypes)) = true ∧
      PackageShape.Input value.value := by
  cases source with
  | scalar _ read =>
    have original := ((inputs file ctx catalog static (initial ctx)).recognizes _ p value bounded).mp read
    obtain ⟨facts, checked⟩ := input_checked readers arrays started bounded original
    exact ⟨facts, checked, (NativeInput.checked_schemas checked).1, input_shape empty original⟩
  | getter read allowed =>
    have original := (Getter.read_iff bounded).mp read
    have children := fun formal q v (later : p < q) (last : q ≤ file.prefixBytes.length + 1)
        (source : (inputs file ctx catalog static (initial ctx)).At formal q v) =>
      input_checked readers arrays (Nat.le_trans started (Nat.le_of_lt later)) last source
    have facts := original.materialize_in_unit started bounded valid
      (fun f q v later last parsed => (children f q v later last parsed).1)
    have checked := getter_input_checked original.header.result.1
      (original.header.result_bounded typed completed) allowed
      (original.check_bodies started bounded valid completed same _ children)
    exact ⟨facts, checked, (NativeInput.checked_schemas checked).1, getter_shape empty original⟩

theorem OutputAt.start {file catalog static formal s out v acquired}
    (source : OutputAt file catalog static formal s out v acquired)
    (bounded : s.frame.position ≤ file.prefixBytes.length + 1) :
    s.frame.position < PackageBody.outputStart file.prefixBytes s := by
  let text := file.prefixBytes
  let first := skipAt text s.frame.position
  let last := nameAfter text first
  have position := source.valueSource.position (fixedAfter_result_bound text last ":=" false (by decide))
  have name := Expressions.model_name_advances text first (Expressions.model_fixed_input_nonzero text last ":=" false position)
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (skipAt_advances text s.frame.position bounded (Nat.ne_of_gt name.1)) name.2)
    (Expressions.model_fixed_advances text last ":=" false (Expressions.model_name_valid text first) (by decide) position)

/-- Every Current row, including a whole protected getter, supplies the same
checked operand and obligation record used by the output runtime. -/
theorem OutputsAt.checked {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out)
    (valid : file.Valid) (typed : catalog.library.Typed)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (same : SameDeclarations (CatalogDeclarations.lookup catalog (PackageBody.context s).arrayTypes) static)
    (first : file.first ≤ s.frame.position) (bound : s.frame.position ≤ file.prefixBytes.length + 1)
    (readers : Statements.ReaderFacts file (PackageBody.context s) catalog static
      (initializerLengths file.prefixBytes (PackageBody.context s)))
    (arrays : (PackageBody.context s).ArraysReady file.prefixBytes) (empty : (PackageBody.context s).arrayNames = []) :
    ∀ row ∈ rows.map Row.original, PackageBody.CheckedOutput file (PackageBody.context s) static row := by
  induction source with
  | nil => simp
  | skip _ _ ih => exact ih same first bound readers arrays empty
  | @add i rest s next rows out v acquired step _ ih =>
    have changed := congrArg (fun q => procedurePrefixContext q 0) step.fields
    have ctx : PackageBody.context next = PackageBody.context s := changed
    have later := ih (ctx ▸ same) (Nat.le_trans first (Nat.le_of_lt step.progress))
      (step.following ▸ fixedAfter_result_bound _ _ ";" false (by decide)) (ctx ▸ readers) (ctx ▸ arrays) (ctx ▸ empty)
    rw [ctx] at later
    intro row member
    rcases List.mem_cons.mp member with rfl | tail
    · have checked := step.valueSource.checked valid typed completed same readers arrays empty
        (Nat.le_trans first (Nat.le_of_lt (step.start bound)))
        (fixedAfter_result_bound _ _ ":=" false (by decide))
      exact ⟨checked.1, checked.2.1, checked.2.2.1, checked.2.2.2⟩
    · exact later row tail

theorem OutputsAt.execution {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out)
    (valid : file.Valid) (typed : catalog.library.Typed)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup catalog (PackageBody.context s).arrayTypes) static)
    (first : file.first ≤ s.frame.position) (bound : s.frame.position ≤ file.prefixBytes.length + 1)
    (readers : Statements.ReaderFacts file (PackageBody.context s) catalog static
      (initializerLengths file.prefixBytes (PackageBody.context s)))
    (arrays : (PackageBody.context s).ArraysReady file.prefixBytes) (empty : (PackageBody.context s).arrayNames = [])
    {reached : Bodies} (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ flow, body.Sound ((callerAt (PackageBody.context s)).Allows flow))
    {state} (allowed : (callerAt (PackageBody.context s)).Allows (ExpressionFunctions.initialFlow (PackageBody.context s)) state) :
    discharged (OutputPrefix.schemas s.frame 0 static (rows.map Row.original)) = true ∧
      ∃ values, OutputPrefix.evaluate s.frame 0 reached state (rows.map Row.original) = some values ∧
        ArgumentsFit ((rows.map Row.original).map (OutputPrefix.Row.domain s.frame 0)) values := by
  have observed := source.checked valid typed completed declarations first bound readers arrays empty
  constructor
  · apply List.all_eq_true.mpr
    intro obligation member
    obtain ⟨row, present, included⟩ := List.mem_flatMap.mp member
    exact List.all_eq_true.mp (observed row present).discharged obligation included
  · exact OutputPrefix.checked_evaluation (fun row member => ⟨(observed row member).source,
      (observed row member).checked⟩) same safe allowed

/-- The reached structural frame provides the ordinary output reader domain;
neither branch's checked-result facts are assumptions of this helper. -/
theorem OutputsAt.checked_frame {file h s rows out static indices}
    (source : OutputsAt file h.signature.info h.catalog static indices s rows out)
    (valid : file.Valid) (frame : PackageBody.Frame file h s)
    (completed : h.signature.info.completed ≤ h.signature.info.routines.length)
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (PackageBody.context s).arrayTypes) static) :
    ∀ row ∈ rows.map Row.original, PackageBody.CheckedOutput file (PackageBody.context s) static row := by
  have reached := frame.statementFrame.context valid static false
  have readers : Statements.ReaderFacts file (PackageBody.context s) h.catalog static
      (initializerLengths file.prefixBytes (PackageBody.context s)) := by
    refine ⟨?_, reached.scalars.toBaseReady, frame.valid.booleans.1, rfl⟩
    unfold reachedSource
    exact reachedDepth_valid reached _
  exact source.checked valid frame.typed completed same frame.first frame.valid.1 readers
    frame.valid.arrays.1 frame.closed.arrayNames

private theorem slot_apart (bound : Nat) (info : Metadata) (kind : ScalarKind) (rows : List ApplicationPackageFrameLayout.Row)
    (slot name : Nat) (within : name ≤ bound) (apart : ∀ row ∈ rows, row.first ≠ name) :
    slotAddress bound info kind rows slot ≠ .local name := by
  unfold slotAddress
  split
  · rename_i live
    have active : slot - 1 < rows.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem active, Option.getD_some]
    unfold rowAddress
    split
    · intro impossible; cases impossible
    · intro equal
      exact apart _ (List.getElem_mem _) (Address.local.inj equal)
  · intro equal
    have := Address.local.inj equal
    omega

private theorem formal_apart {s : InitializationFrame} {info : Metadata} {formals : List Formal}
    (visible : LocalFrame info.states formals s.frame) {bound} (bounded : s.frame.position ≤ bound + 1)
    {f : Formal} (member : f ∈ formals) (cell : Cell) :
    (layout bound info (PackageBody.context s)).place cell ≠ .local (formalInput f).target := by
  have before := visible.outputBefore f member
  have small : f.bodyName.first ≤ bound := by omega
  have rows := context_rows (⟨s.frame, false, false⟩ : ScanResult)
  have i : scalarRows (PackageBody.context s) = integerRows s.frame := rows.1
  have b : booleanRows (PackageBody.context s) = flagRows s.frame := rows.2
  cases cell with
  | integer slot =>
    have apart := slot_apart bound info .integer (integerRows s.frame) slot f.bodyName.first small
      (fun r hr => visible.scalarApart r hr f member)
    simp only [FrameLayout.place, layout, i, formalInput]
    split
    · cases f.kind <;> simp
    · rename_i address placed
      cases kind : f.kind <;> simp_all
  | boolean slot =>
    have apart := slot_apart bound info .boolean (flagRows s.frame) slot f.bodyName.first small
      (fun r hr => visible.flagApart r hr f member)
    simp only [FrameLayout.place, layout, b, formalInput]
    split
    · cases f.kind <;> simp
    · rename_i address placed
      cases kind : f.kind <;> simp_all

private theorem state_preserved (runtime : Statements.Runtime) (layout : FrameLayout) (cell : Cell)
    (value : ScalarFunctions.Value) (apart : ∀ other, layout.place other ≠ .local cell) :
    (OutputPrefix.writeLocal runtime cell value).state layout = runtime.state layout := by
  have equal : (runtime.shared.write (.local cell) value).view layout = runtime.shared.view layout := by
    apply frame_ext
    intro other
    rw [SharedState.view_read, SharedState.view_read, SharedState.read_write_other (apart other)]
  unfold Statements.Runtime.state OutputPrefix.writeLocal
  simp only [equal]

private theorem package_install (rows : List OutputPrefix.Row) (formals : List Formal)
    (matched : rows.map OutputPrefix.Row.formal = formals.map PackageBody.outputFormal)
    (values : List ScalarFunctions.Value) (runtime : Statements.Runtime) :
    OutputPrefix.install PackageBody.outputCell rows values runtime = PackageBody.bindOutputs formals values runtime := by
  induction rows generalizing formals values runtime with
  | nil =>
    cases formals <;> simp_all [OutputPrefix.install, PackageBody.bindOutputs, bindInputs]
  | cons row rows ih =>
    cases formals with
    | nil => simp at matched
    | cons f fs =>
      obtain ⟨head, tail⟩ := List.cons.inj matched
      have target : PackageBody.outputCell row = (formalInput f).target := by
        simp only [PackageBody.outputCell, head, PackageBody.outputFormal, formalInput]
        cases f.kind <;> rfl
      cases values with
      | nil => rfl
      | cons value vs =>
        simp only [OutputPrefix.install, ih fs tail, target]
        rfl

/-- Through the entire written sequence the fixed package read layout cannot
name the local storage of an output. Its globals and its non-scalar inputs are
also preserved. Thus even nested calls that read private state receive the
same arguments and the same captured globals. -/
theorem OutputsAt.sequential_eq {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out)
    (visible : LocalFrame info.states (chosen true info indices) s.frame)
    (bounded : s.frame.position ≤ file.prefixBytes.length + 1) (bodies : Bodies) (runtime : Statements.Runtime) :
    let view := layout file.prefixBytes.length info (PackageBody.context s)
    OutputPrefix.execute s.frame 0 bodies view PackageBody.outputCell (rows.map Row.original) runtime =
      (OutputPrefix.evaluate s.frame 0 bodies (runtime.state view) (rows.map Row.original)).map
        (fun values => PackageBody.bindOutputs (chosen true info indices) values runtime) := by
  let view := layout file.prefixBytes.length info (PackageBody.context s)
  have disjoint (written : OutputPrefix.Row) (present : written ∈ rows.map Row.original) (cell : Cell) :
      view.place cell ≠ .local (PackageBody.outputCell written) := by
    have placed : written.formal ∈ (rows.map Row.original).map OutputPrefix.Row.formal := List.mem_map_of_mem present
    rw [source.formals] at placed
    obtain ⟨f, member, matched⟩ := List.mem_map.mp placed
    have target : PackageBody.outputCell written = (formalInput f).target := by
      simp only [PackageBody.outputCell, ← matched, PackageBody.outputFormal, formalInput]
      cases f.kind <;> rfl
    rw [target]
    exact formal_apart visible bounded member cell
  change OutputPrefix.execute s.frame 0 bodies view PackageBody.outputCell (rows.map Row.original) runtime = _
  rw [OutputPrefix.execute_eq_evaluate]
  · exact congrArg (fun f => Option.map f (OutputPrefix.evaluate s.frame 0 bodies (runtime.state view) (rows.map Row.original)))
      (funext fun values => package_install (rows.map Row.original) _ source.formals values runtime)
  · intro written member rhs _ initial v
    unfold OutputPrefix.Row.valueIn
    rw [state_preserved initial view (PackageBody.outputCell written) v (disjoint written member)]


theorem output_evaluation_agrees {file : OriginalFile} {info : Metadata} {s : InitializationFrame}
    {rows : List OutputPrefix.Row} {static : Bodies} {p : Prefix} {schema : StateSchema} {cells : List Cell}
    (prefixValid : p.Valid schema) (checked : ∀ row ∈ rows, PackageBody.CheckedOutput file (PackageBody.context s) static row)
    (contexts : ∀ row ∈ rows, procedurePrefixContext row.frame 0 = PackageBody.context s)
    (covered : ∀ cell ∈ rows.flatMap (PackageBody.outputReads file.prefixBytes.length info p), cell ∈ cells)
    {left right : ScalarFunctions.Frame} (leftFit : schema.Fits left) (rightFit : schema.Fits right)
    (same : EqualOn cells left right) (stores : Stores) :
    let frame := layout file.prefixBytes.length info (PackageBody.context s)
    OutputPrefix.evaluate s.frame 0 (p.bodies right) ((PackagePhysical.runtime right stores).state frame) rows =
      OutputPrefix.evaluate s.frame 0 (p.bodies left) ((PackagePhysical.runtime left stores).state frame) rows := by
  let frame := layout file.prefixBytes.length info (PackageBody.context s)
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have head := checked row List.mem_cons_self
    have rowContext := contexts row List.mem_cons_self
    have locations : SharedAgreement (ReadEffects.Footprint.complete frame p.reads row.input.value.term row.input.value.nested)
        (PackagePhysical.runtime left stores).shared (PackagePhysical.runtime right stores).shared := by
      refine ⟨same.mono (fun cell found => covered cell (List.mem_append_left _ ?_)), rfl⟩
      change cell ∈ ReadEffects.Footprint.complete (layout file.prefixBytes.length info (procedurePrefixContext row.frame 0))
        p.reads row.input.value.term row.input.value.nested
      rw [rowContext]
      exact found
    have first := ReadEffects.Locality.complete_agrees ((PackagePhysical.runtime left stores).state frame) frame
      (callerAt (PackageBody.context s)) row.input.value.nested row.input.value.term prefixValid leftFit rightFit head.shape.1 head.shape.2 locations
    have rest := ih (fun x member => checked x (List.mem_cons_of_mem _ member))
      (fun x member => contexts x (List.mem_cons_of_mem _ member))
      (fun cell member => covered cell (List.mem_append_right _ member))
    change row.input.value.term.evaluate (evaluateAt (expressionActualOps (callerAt (procedurePrefixContext s.frame 0)))
        row.input.value.nested (p.bodies right)) ((PackagePhysical.runtime right stores).state (layout file.prefixBytes.length info (PackageBody.context s))) =
      row.input.value.term.evaluate (evaluateAt (expressionActualOps (callerAt (procedurePrefixContext s.frame 0)))
        row.input.value.nested (p.bodies left)) ((PackagePhysical.runtime left stores).state (layout file.prefixBytes.length info (PackageBody.context s))) at first
    simp only [OutputPrefix.evaluate, rest, first]

end Silver.Packages.ProtectedObjects.OrdinaryOutputs
