module

public import Silver.ScalarArrayGrammarSyntax
public import Silver.ScalarArrayExpressionRecognition
public import Silver.ScalarFunctionArrayShape

@[expose] public section

namespace Silver.ScalarExpression.ArrayGrammar

private theorem noArray_of_readsOnly {allowed : Nat → Prop} {expression : Integer.Expr}
    (reads : expression.ReadsOnly allowed) : expression.hasArray = false := by
  induction expression <;> simp_all [Integer.Expr.ReadsOnly, Integer.Expr.hasArray]

private def FrameShape (names : Environment) (frame : List (Nat × Integer.ArrayDescriptor)) (mode : ArrayReadMode)
    (expression : Integer.Expr) : Prop :=
  ScalarFunctions.frameExpression frame expression = true ∧
    (mode = .noElements → expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length))

private theorem literal_shape (names : Environment) (frame : List (Nat × Integer.ArrayDescriptor))
    (mode : ArrayReadMode) (value : Int) : FrameShape names frame mode (.literal value) :=
  ⟨rfl, fun _ => trivial⟩

private theorem unary_shape {names frame mode value} (good : FrameShape names frame mode value.expression)
    (negative : Bool) : FrameShape names frame mode (unary value negative).expression := by
  cases negative <;> simpa only [unary, Bool.false_eq_true, ↓reduceIte,
    FrameShape, ScalarFunctions.frameExpression, Integer.Expr.ReadsOnly] using good

private theorem binary_shape {names frame mode left right value operator}
    (a : FrameShape names frame mode left.expression) (b : FrameShape names frame mode right.expression)
    (found : binary left right operator = some value) : FrameShape names frame mode value.expression := by
  unfold binary at found
  repeat' first | split at found | cases found
  all_goals
    constructor
    · simp only [ScalarFunctions.frameExpression, a.1, b.1, Bool.and_self]
    · intro disabled
      exact ⟨a.2 disabled, b.2 disabled⟩

private theorem frameProperty (names : Environment) (frame : List (Nat × Integer.ArrayDescriptor)) (mode : ArrayReadMode) :
    Precedence.ClosedProperty (FrameShape names frame mode) where
  literal := literal_shape names frame mode
  grouped _ good := good
  absolute _ good := good
  signed _ sign good := unary_shape good sign
  binary left right joined := binary_shape left right joined

private theorem parseFuel_frameShapeWithReads {fuel : Nat} {text : Source} {position maskFirst maskAfter : Nat}
    {names : Environment} {arrays : ArrayBindings.Table} {allowSign : Bool}
    {arrayReads : ArrayReadMode} {value : Parsed}
    {frame : List (Nat × Integer.ArrayDescriptor)}
    (members : ∀ item ∈ arrays.items, item.isBoolean = false → (item.typeId, item.viewDescriptor) ∈ frame)
    (bound : position ≤ text.length + 1)
    (found : parseFuel fuel text position names arrays maskFirst maskAfter allowSign arrayReads = some value) :
    ScalarFunctions.frameExpression frame value.expression = true ∧
      (arrayReads = .noElements → value.expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length)) := by
  change FrameShape names frame arrayReads value.expression
  obtain ⟨depth, source⟩ := parseFuel_source bound found
  refine Precedence.nestedDepth_preserves_modes (frameProperty names frame) ?_ depth arrayReads allowSign _ _ source
  intro Child children mode p v leaf
  cases leaf with
  | ordinary _ _ reading => exact ⟨by cases reading <;> rfl, fun _ => atom_readsOnly reading⟩
  | shape => exact literal_shape ..
  | @indexed bytes after target opened closed index _ _ _ _ _ _ _ _ lookupTarget present kind enabled _ _ child _ _ =>
    let item := ArrayBindings.binding arrays.items target
    have itemMember : item ∈ arrays.items := ArrayBindings.binding_mem (by omega)
      (by rw [← lookupTarget]; exact ArrayBindings.lookup_bound ..)
    have member := members item itemMember kind
    have presentFrame : frame.any (fun input => input.2 == item.viewDescriptor) = true :=
      List.any_eq_true.mpr ⟨(item.typeId, item.viewDescriptor), member, by simp⟩
    have indexShape := children .noElements _ _ child
    constructor
    · change (_ && _ && _) = true
      rw [presentFrame, noArray_of_readsOnly (indexShape.2 rfl), indexShape.1]
      rfl
    · intro disabled
      exact False.elim (enabled disabled)

theorem parseFuel_frameShape {fuel : Nat} {text : Source} {position maskFirst maskAfter : Nat}
    {names : Environment} {arrays : ArrayBindings.Table} {allowSign : Bool}
    {arrayReads : ArrayReadMode} {value : Parsed}
    {frame : List (Nat × Integer.ArrayDescriptor)}
    (members : ∀ item ∈ arrays.items, item.isBoolean = false → (item.typeId, item.viewDescriptor) ∈ frame)
    (bound : position ≤ text.length + 1)
    (found : parseFuel fuel text position names arrays maskFirst maskAfter allowSign arrayReads = some value) :
    ScalarFunctions.frameExpression frame value.expression = true ∧
      (arrayReads = .noElements → value.expression.hasArray = false) := by
  have shape := parseFuel_frameShapeWithReads members bound found
  exact ⟨shape.1, fun disabled => noArray_of_readsOnly (shape.2 disabled)⟩

theorem At.frameExpression {text names position expression result maskFirst maskAfter allowSign arrays initials elaborating arrayReads}
    (parsed : At text names position expression result maskFirst maskAfter allowSign arrays initials elaborating arrayReads)
    {frame : List (Nat × Integer.ArrayDescriptor)}
    (members : ∀ item ∈ arrays.items, item.isBoolean = false → (item.typeId, item.viewDescriptor) ∈ frame) :
    ScalarFunctions.frameExpression frame expression = true :=
  (parseFuel_frameShape members parsed.positionBound parsed.grammar).1

theorem parseFuel_noElements_readsOnly {fuel : Nat} {text : Source} {position maskFirst maskAfter : Nat}
    {names : Environment} {arrays : ArrayBindings.Table} {allowSign : Bool} {value : Parsed}
    (bound : position ≤ text.length + 1)
    (found : parseFuel fuel text position names arrays maskFirst maskAfter allowSign .noElements = some value) :
    value.expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length) := by
  let frame := arrays.items.map (fun item => (item.typeId, item.viewDescriptor))
  have members : ∀ item ∈ arrays.items, item.isBoolean = false → (item.typeId, item.viewDescriptor) ∈ frame := by
    intro item member _
    exact List.mem_map.mpr ⟨item, member, rfl⟩
  exact (parseFuel_frameShapeWithReads members bound found).2 rfl

theorem At.noElements_readsOnly {text names position expression result maskFirst maskAfter allowSign arrays initials elaborating}
    (parsed : At text names position expression result maskFirst maskAfter allowSign arrays initials elaborating .noElements) :
    expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length) :=
  parseFuel_noElements_readsOnly parsed.positionBound parsed.grammar

theorem At.noElements {text names position expression result maskFirst maskAfter allowSign arrays initials elaborating}
    (parsed : At text names position expression result maskFirst maskAfter allowSign arrays initials elaborating .noElements) :
    expression.hasArray = false :=
  noArray_of_readsOnly parsed.noElements_readsOnly

theorem SourceAt.noArray_readsOnly {text names arrays maskFirst maskAfter mode allowSign position value}
    (source : SourceAt text names arrays maskFirst maskAfter mode allowSign position value)
    (absent : value.expression.hasArray = false) :
    value.expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length) := by
  obtain ⟨depth, reading⟩ := source
  refine Precedence.nestedDepth_preserves (noArrayReadsOnlyProperty _) ?_ depth mode allowSign _ _ reading absent
  intro _ _ _ _ _ leaf noArray
  cases leaf with
  | ordinary _ _ atom => exact atom_readsOnly atom
  | shape => trivial
  | indexed => contradiction

theorem At.noArray_readsOnly {text names position expression result maskFirst maskAfter allowSign arrays initials elaborating mode}
    (parsed : At text names position expression result maskFirst maskAfter allowSign arrays initials elaborating mode)
    (absent : expression.hasArray = false) :
    expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length) :=
  parsed.source.noArray_readsOnly absent

theorem At.static_noArray {text names position expression result maskFirst maskAfter allowSign arrays initials elaborating mode}
    (parsed : At text names position expression result maskFirst maskAfter allowSign arrays initials elaborating mode)
    (fixed : result.isStatic = true) : expression.hasArray = false := by
  have staticExpr := parsed.staticValue.symm.trans fixed
  clear parsed fixed
  induction expression <;> simp_all [isStatic, Integer.Expr.hasArray]

end Silver.ScalarExpression.ArrayGrammar
