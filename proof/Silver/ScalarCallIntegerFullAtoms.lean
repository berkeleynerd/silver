module

public import Silver.ScalarCallIntegerFullAtomsHead
public import Silver.ScalarCallIntegerFullAtomsIndex
public import Silver.PredicateFlowInvariant

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Predicate PackageBindings ScalarReadEffects ScalarExpression ScalarExpression.Native OutputReader ArrayBindings.InitializerCells

private theorem element_read {text : Source} (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (m c : NameSpan) (mode : ArrayReadMode) (leaf indices : Grammar text IntegerOperand) (p : Nat) :
    (elements names arrays m c mode leaf indices).read p =
      (match leaf.read p with
       | some v => some v
       | none => (readArrayHead text names arrays m c mode p false).bind fun h =>
           (indices.read h.opened).bind (closedIndex text h.item)) := by
  simp only [elements, elementsOf, integerComponent]
  cases parsed : leaf.read p with
  | some => rfl
  | none =>
    cases head : readArrayHead text names arrays m c mode p false with
    | none => rfl
    | some row =>
      cases child : indices.read row.opened <;> simp [child, Bind.bind, Option.bind, closedIndex]


theorem noncall_frame (file : OriginalFile) (f : AtomSource.Frame) (user child)
    (names : f.execContext.scalarNames = f.names) (tables : f.execContext.arrayTable = f.arrays)
    (bodies : Bodies) (flow : Flow) (indices : Grammar file.prefixBytes IntegerOperand)
    (mode : ArrayReadMode) (p : Nat) (bound : p ≤ file.prefixBytes.length + 1)
    (valid : ValidText file.prefixBytes) (mask : ValidMask file.prefixBytes f.maskFirst f.maskAfter)
    (contextMask : ValidMask file.prefixBytes f.execContext.maskFirst f.execContext.maskAfter)
    (capacity : f.names.length ≤ ArrayBindings.scalarLimit)
    (projected : ∀ i, 0 < i → i ≤ f.names.length → (FlowReader.bindingAt f.names f.facts f.declarationCount i).bounds.Bounded)
    (arrays : ArrayBindings.ValidTable file.prefixBytes f.arrays)
    (cells : ∀ slot, 0 < slot → slot ≤ ArrayBindings.maxElements → (f.initials slot).Bounded)
    (ranges : flow.scalars = projectRanges f.arrays.items f.initials f.elaborating (FlowReader.pointRanges f.names f.facts f.declarationCount))
    (noCall : integerCallGuard file f.execContext f.catalog ⟨f.maskFirst, f.maskAfter⟩ f.names p = false)
    (index : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 →
      child f file.prefixBytes q true .noElements = integerResult ⟨f.execContext, f.catalog, f.watch⟩ bodies flow (indices.read q)) :
    AtomSource.evaluate (AtomSource.modelCalls user (indexAt child)) f file.prefixBytes p mode =
      integerResult ⟨f.execContext, f.catalog, f.watch⟩ bodies flow
        ((elements f.names f.arrays ⟨f.maskFirst, f.maskAfter⟩ ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ mode
          (unmasked ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ (objects file.prefixBytes f.names f.arrays ⟨f.maskFirst, f.maskAfter⟩))
          indices).read p) := by
  let text := file.prefixBytes
  let l := AtomSource.physicalLocals f text p
  let n := ScalarLiteral.read text l.first
  let m : NameSpan := ⟨f.maskFirst, f.maskAfter⟩
  let origin : ReadEffects.Context := ⟨f.execContext, f.catalog, f.watch⟩
  let item := ArrayBindings.binding f.arrays.items l.target
  let opened := symbol text l.reference.after 40
  let query := ArrayAttributes.parse text p f.names f.arrays m.first m.after false
  let applyHead := fun h : ArrayHead => (indices.read h.opened).bind (closedIndex text h.item)
  let head := if l.reference.after ≠ 0 ∧ AtomSource.masks f text l.reference = false ∧ l.index = 0 ∧ l.reference.qualifierFirst = 0 ∧
      ¬blockedIndex f l mode ∧ ¬(opened = 0 ∨ item.isBoolean) then some (ArrayHead.mk opened item) else none
  let rest := head.bind applyHead
  let observe (v : AtomSource.Value) := v.eval (AtomSource.modelCalls user (indexAt child)) f text p l mode n
  let project := integerResult origin bodies flow
  have spelling : l.reference = QualifiedNames.read text p := QualifiedNames.read_skipped ..
  have readSlot : ScalarExpression.lookup text f.names l.reference.first l.reference.after l.reference.qualifierFirst l.reference.qualifierAfter = l.index := rfl
  have notCall : AtomSource.selected f text p mode ≠ .call := by
    intro selected
    have chosen := (integerCallGuard_iff_physical file f p mode (fun _ => congrArg ArrayBindings.Table.items tables.symm)).mpr selected
    rw [noCall] at chosen
    contradiction
  have selector : AtomSource.selected f text p mode =
      (if l.first = 0 ∨ text.length < l.first then .invalid
       else if n.after ≠ 0 then .literal else if l.reference.after = 0 then .invalid
       else if AtomSource.masks f text l.reference then .invalid else if l.index ≠ 0 then .scalar
       else if AtomSource.userCandidate f text l then .call else if l.reference.qualifierFirst ≠ 0 then .invalid
       else if symbol text l.reference.after 39 ≠ 0 then .attribute else if blockedIndex f l mode then .invalid else .array) := rfl
  rw [AtomSource.evaluate_selected, element_read, object_syntax f text valid mask contextMask p bound,
    head_syntax f text mode valid mask contextMask bound]
  change observe (AtomSource.selected f text p mode) =
    project (match (if l.first = 0 ∨ text.length < l.first then none
      else if n.after ≠ 0 then some (scalarAtom ⟨n.after, .literal (signedValue n.value false)⟩)
      else if l.reference.after = 0 ∨ AtomSource.masks f text l.reference then none
      else if l.index ≠ 0 then some (scalarAtom ⟨l.reference.after, .name l.index⟩)
      else query.map shapeAtom) with | some v => some v | none => rest)
  rw [selector] at notCall ⊢
  by_cases outside : l.first = 0 ∨ text.length < l.first
  · have unnamed : l.reference.after = 0 := by
      rcases outside with zero | past
      · change (QualifiedNames.read text l.first).after = 0
        rw [zero]; rfl
      · apply Classical.byContradiction
        intro h
        have high := (QualifiedNames.read_success text l.first (skip_bounds text p bound).2 h).2.2
        omega
    simp [outside, rest, head, unnamed]
    rfl
  · simp only [outside, ↓reduceIte] at notCall ⊢
    by_cases number : n.after ≠ 0
    · simp only [ite_eq_left number]
      exact literal_atom origin bodies flow n number
    · simp only [ite_eq_right number] at notCall ⊢
      by_cases unnamed : l.reference.after = 0
      · simp [unnamed, rest, head]; rfl
      · simp only [unnamed, false_or, ↓reduceIte] at notCall ⊢
        by_cases hidden : AtomSource.masks f text l.reference = true
        · simp [hidden, rest, head]; rfl
        · simp only [Bool.eq_false_iff.mpr hidden, Bool.false_eq_true, ↓reduceIte] at notCall ⊢
          have visible := Bool.eq_false_iff.mpr hidden
          by_cases scalar : l.index ≠ 0
          · simp only [ite_eq_left scalar]
            have slot := ScalarExpression.lookup_bound text f.names l.reference.first l.reference.after l.reference.qualifierFirst l.reference.qualifierAfter
            rw [readSlot] at slot
            have positive := Nat.pos_of_ne_zero scalar
            have physical : flow.scalars l.index = some (FlowReader.bindingAt f.names f.facts f.declarationCount l.index).bounds := by
              rw [ranges, projectRanges_scalar _ _ _ _ (Nat.le_trans slot capacity)]
              simp only [FlowReader.pointRanges, positive, slot, and_self, ↓reduceIte]
            exact scalar_atom user (indexAt child) f text p mode l n bodies flow names readSlot scalar unnamed physical (projected _ positive slot)
          · have unbound := Classical.not_not.mp scalar
            simp only [ite_eq_right scalar] at notCall ⊢
            have ordinary : ¬ AtomSource.userCandidate f text l := by
              intro call
              exact notCall (ite_eq_left call)
            rw [ite_eq_right ordinary]
            have noQuery (bad : l.reference.qualifierFirst ≠ 0 ∨ symbol text l.reference.after 39 = 0) : query = none := by
              cases parsed : query with
              | none => rfl
              | some q =>
                have guards := attribute_guards (mask := m) parsed
                rw [← spelling] at guards
                rcases bad with qualified | unticked
                · exact False.elim (qualified guards.2.2.1)
                · exact False.elim (guards.2.2.2.2.2 unticked)
            by_cases qualified : l.reference.qualifierFirst ≠ 0
            · simp [qualified, noQuery (Or.inl qualified), rest, head]
              rfl
            · have bare := Classical.not_not.mp qualified
              rw [ite_eq_right qualified]
              by_cases tick : symbol text l.reference.after 39 ≠ 0
              · rw [ite_eq_left tick]
                have inactive : rest = none := by simp [rest, head, opened, no_open_at_attribute tick]
                rw [inactive]
                have attr := attribute_atom origin bodies flow f.names f.arrays arrays p m.first m.after bound
                change observe .attribute = project (query.map shapeAtom) at attr
                cases parsed : query <;> simpa only [parsed, Option.map_some, Option.map_none] using attr
              · have missing := noQuery (Or.inr (Classical.not_not.mp tick))
                simp only [ite_eq_right tick, missing, Option.map_none]
                by_cases blocked : blockedIndex f l mode
                · simp [blocked, rest, head]; rfl
                · rw [ite_eq_right blocked]
                  have target : l.target ≠ 0 := fun gone => blocked (Or.inl gone)
                  have physical : l.target = ArrayBindings.lookup text f.arrays.items l.reference.first l.reference.after := by
                    change (if l.reference.qualifierFirst = 0 then _ else 0) = _
                    rw [ite_eq_left bare]
                    rfl
                  have member := ArrayBindings.binding_mem (names := f.arrays.items) (Nat.pos_of_ne_zero target)
                    (physical ▸ ArrayBindings.lookup_bound text f.arrays.items l.reference.first l.reference.after)
                  have extent := (QualifiedNames.read_success text p bound (spelling ▸ unnamed)).2.2
                  rw [← spelling] at extent
                  have parsed := index_atom f text origin bodies flow _ ranges arrays cells child indices p l.reference.after l.target
                    (Nat.le_of_lt extent.1) extent.2 member index
                  change observe .array = project (if opened = 0 ∨ item.isBoolean then none else applyHead ⟨opened, item⟩) at parsed
                  change observe .array = project (head.bind applyHead)
                  have normalized : head = (if opened = 0 ∨ item.isBoolean then none else some (ArrayHead.mk opened item)) := by
                    simp only [head, not_false_eq_true, visible, unbound, bare, blocked, true_and]
                    split <;> simp_all
                  rw [normalized]
                  by_cases failed : opened = 0 ∨ item.isBoolean <;>
                    simpa only [failed, ↓reduceIte, Option.bind_some, Option.bind_none] using parsed

/-- The physical atom in a reached executable or initializer context observes
the same full result as the original mixed grammar. Initializer cells may have
different lower and upper endpoints. Both native masks keep their own values. -/
theorem noncall_projection (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (watch : WatchedObject) (bodies : Bodies) (facts : ActiveFlow) (cells : Storage)
    (user : FlatReader.UserCall) (child : AtomSource.Frame → Source → Nat → Bool → ArrayReadMode → FullResult)
    (indices : Grammar file.prefixBytes IntegerOperand) (p : Nat) (mode : ArrayReadMode)
    (bound : p ≤ file.prefixBytes.length + 1) (valid : ValidText file.prefixBytes)
    (readerMask : ValidMask file.prefixBytes mask.first mask.after)
    (contextMask : ValidMask file.prefixBytes ctx.maskFirst ctx.maskAfter)
    (names : ValidEnvironment file.prefixBytes ctx.scalarNames)
    (arrays : ArrayBindings.ValidTable file.prefixBytes ctx.arrayTable)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (machine : facts.model.scalars.Bounded)
    (bounded : ∀ slot, 0 < slot → slot ≤ ArrayBindings.maxElements → (cells slot).Bounded)
    (noCall : integerCallGuard file ctx catalog mask ctx.scalarNames p = false)
    (index : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 →
      child (atomFrame ctx catalog mask watch facts cells) file.prefixBytes q true .noElements =
        integerResult ⟨ctx, catalog, watch⟩ bodies (ArrayBindings.InitializerCells.flow ctx facts cells) (indices.read q)) :
    AtomSource.evaluate (AtomSource.modelCalls user (indexAt child)) (atomFrame ctx catalog mask watch facts cells) file.prefixBytes p mode =
      integerResult ⟨ctx, catalog, watch⟩ bodies (ArrayBindings.InitializerCells.flow ctx facts cells)
        ((elements ctx.scalarNames ctx.arrayTable mask ⟨ctx.maskFirst, ctx.maskAfter⟩ mode
          (unmasked ⟨ctx.maskFirst, ctx.maskAfter⟩ (objects file.prefixBytes ctx.scalarNames ctx.arrayTable mask)) indices).read p) := by
  let f := atomFrame ctx catalog mask watch facts cells
  have ready := ScalarMetadata.readingNames_valid (declarations := ctx.declarationCount) names compatible.count machine
  have current : ∀ i, 0 < i → i ≤ f.names.length → (FlowReader.bindingAt f.names f.facts f.declarationCount i).bounds.Bounded := by
    intro slot positive validSlot
    rw [← FlowReader.projected_binding _ _ _ _ positive validSlot]
    change (binding (ScalarMetadata.readingNames ctx.scalarNames ctx.declarationCount (FlowReader.coveringFlow ctx.scalarNames facts)) slot).bounds.Bounded
    rw [FlowReader.covering_full compatible.count]
    apply binding_bounded ready positive
    rw [ScalarMetadata.readingNames_length]
    exact validSlot
  have ranges : (ArrayBindings.InitializerCells.flow ctx facts cells).scalars =
      projectRanges f.arrays.items cells f.elaborating (FlowReader.pointRanges ctx.scalarNames facts ctx.declarationCount) := by
    rw [point_ranges_model compatible]
    rfl
  exact noncall_frame file f user child rfl rfl bodies _ indices mode p bound valid readerMask contextMask
    names.1 current arrays bounded ranges noCall index

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
