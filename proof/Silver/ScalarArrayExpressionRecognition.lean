module

public import Silver.ScalarArrayExpressionGrammar
public import Silver.ScalarPrecedenceProperties

@[expose] public section

namespace Silver.ScalarExpression

theorem parseArraysFuel_bounds {fuel : Nat} {text : Source} {position maskFirst maskAfter : Nat}
    {names : Environment} {arrays : ArrayBindings.Metadata} {allowSign : Bool} {value : Parsed}
    (bound : position ≤ text.length + 1)
    (found : parseArraysFuel fuel text position names arrays maskFirst maskAfter allowSign = some value) :
    position < value.after ∧ value.after ≤ text.length + 1 :=
  Precedence.readNested_bounds (fun _ _ _ _ _ _ bounded parsed => arrayAtom_bounds bounded parsed)
    fuel () allowSign position value bound found

theorem parseArraysFuel_sound {fuel : Nat} {text : Source} {position maskFirst maskAfter : Nat}
    {names : Environment} {arrays : ArrayBindings.Metadata} {allowSign : Bool} {value : Parsed}
    (bound : position ≤ text.length + 1)
    (found : parseArraysFuel fuel text position names arrays maskFirst maskAfter allowSign = some value) :
    ArraysSyntaxAt text names arrays maskFirst maskAfter allowSign position value :=
  ⟨fuel, Precedence.readNested_depth
    (fun _ _ _ _ _ _ _ bounded source => arrayAtom_sound bounded source) fuel () allowSign _ _ bound found⟩

theorem arrays_syntax_bounds {text : Source} {names : Environment} {arrays : ArrayBindings.Metadata} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed} (bound : position ≤ text.length + 1)
    (parsed : ArraysSyntaxAt text names arrays maskFirst maskAfter allowSign position value) :
    0 < position ∧ position < value.after ∧ value.after ≤ text.length + 1 := by
  obtain ⟨depth, source⟩ := parsed
  exact ⟨Precedence.nestedDepth_start source,
    Precedence.nestedDepth_bounds (fun _ _ _ _ _ bounded leaf => arrayAtom_syntax_bounds bounded leaf)
      depth () allowSign _ _ bound source⟩

theorem parseArraysFuel_complete {text : Source} {names : Environment} {arrays : ArrayBindings.Metadata} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed} (parsed : ArraysSyntaxAt text names arrays maskFirst maskAfter allowSign position value)
    (fuel : Nat) (bound : position ≤ text.length + 1) (enough : text.length + 1 - position < fuel) :
    parseArraysFuel fuel text position names arrays maskFirst maskAfter allowSign = some value := by
  obtain ⟨_, source⟩ := parsed
  exact Precedence.nestedDepth_complete
    (fun _ _ _ _ _ bounded leaf => arrayAtom_syntax_bounds bounded leaf)
    (fun _ _ _ _ limit _ _ _ _ later bounded leaf => arrayAtom_complete bounded (by omega) leaf)
    source fuel bound enough

/-- One current source grammar, with the scalar-only parser reused exactly for
subscripts and for an environment with no array names. -/
def sourceSyntaxAt (text : Source) (names : Environment) (arrays : ArrayBindings.Metadata)
    (maskFirst maskAfter : Nat) (allowSign : Bool) (position : Nat) (value : Parsed) : Prop :=
  match arrays with
  | [] => SyntaxAt text names maskFirst maskAfter allowSign position value
  | _ :: _ => ArraysSyntaxAt text names arrays maskFirst maskAfter allowSign position value

def parseWithArrays (fuel : Nat) (text : Source) (position : Nat) (names : Environment)
    (arrays : ArrayBindings.Metadata) (maskFirst maskAfter : Nat) (allowSign : Bool) : Option Parsed :=
  match arrays with
  | [] => parseFuel fuel text position names maskFirst maskAfter allowSign
  | _ :: _ => parseArraysFuel fuel text position names arrays maskFirst maskAfter allowSign

theorem sourceSyntax_bounds {text : Source} {names : Environment} {arrays : ArrayBindings.Metadata}
    {position maskFirst maskAfter : Nat} {allowSign : Bool} {value : Parsed}
    (bound : position ≤ text.length + 1)
    (parsed : sourceSyntaxAt text names arrays maskFirst maskAfter allowSign position value) :
    0 < position ∧ position < value.after ∧ value.after ≤ text.length + 1 := by
  cases arrays with
  | nil => exact syntax_bounds bound parsed
  | cons => exact arrays_syntax_bounds bound parsed

theorem parseWithArrays_sound {fuel : Nat} {text : Source} {names : Environment}
    {arrays : ArrayBindings.Metadata} {position maskFirst maskAfter : Nat} {allowSign : Bool} {value : Parsed}
    (bound : position ≤ text.length + 1)
    (found : parseWithArrays fuel text position names arrays maskFirst maskAfter allowSign = some value) :
    sourceSyntaxAt text names arrays maskFirst maskAfter allowSign position value := by
  cases arrays with
  | nil => exact parseFuel_sound bound found
  | cons => exact parseArraysFuel_sound bound found

theorem parseWithArrays_complete {text : Source} {names : Environment} {arrays : ArrayBindings.Metadata}
    {position maskFirst maskAfter : Nat} {allowSign : Bool} {value : Parsed}
    (parsed : sourceSyntaxAt text names arrays maskFirst maskAfter allowSign position value)
    (fuel : Nat) (bound : position ≤ text.length + 1) (enough : text.length + 1 - position < fuel) :
    parseWithArrays fuel text position names arrays maskFirst maskAfter allowSign = some value := by
  cases arrays with
  | nil => exact parseFuel_complete parsed fuel bound enough
  | cons => exact parseArraysFuel_complete parsed fuel bound enough

theorem read_eq_summarizeArrays (text : Source) (position : Nat) (names : Environment)
    (maskFirst maskAfter : Nat) (allowSign : Bool) (arrays : ArrayBindings.Metadata)
    (initials : ArrayBindings.Initials) (elaborating : Bool) :
    read text position names maskFirst maskAfter allowSign arrays initials elaborating =
      summarizeArrays names arrays initials elaborating
        (parseWithArrays (text.length + 1) text position names arrays maskFirst maskAfter allowSign) := by
  cases arrays <;> rfl

theorem summarizeArrays_success {names : Environment} {arrays : ArrayBindings.Metadata}
    {initials : ArrayBindings.Initials} {elaborating : Bool} {parsed : Option Parsed}
    (success : (summarizeArrays names arrays initials elaborating parsed).after ≠ 0) :
    ∃ value bounds, parsed = some value ∧ value.after ≠ 0 ∧ leaves value.expression ≤ maxOperands ∧
      value.expression.infer (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) = some bounds ∧
      summarizeArrays names arrays initials elaborating parsed =
        ⟨value.after, bounds, leaves value.expression, isStatic names value.expression⟩ := by
  cases parsed with
  | none => simp [summarizeArrays, invalid] at success
  | some value =>
      simp only [summarizeArrays] at success ⊢
      split at success
      · simp [invalid] at success
      · rename_i good
        cases found : value.expression.infer (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) with
        | none => simp [found, invalid] at success
        | some bounds =>
            refine ⟨value, bounds, rfl, ?_, ?_, found, ?_⟩
            · simp only [found] at success; exact success
            · omega
            · simp only [good, ↓reduceIte]

theorem atom_readsOnly {text : Source} {names : Environment} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed}
    (parsed : AtomAt text names maskFirst maskAfter allowSign position value) :
    value.expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length) := by
  cases parsed with
  | unsigned | signed => trivial
  | @name reference index nonzero within notSign noNumber identifier found positive unmasked =>
      have bounded := lookup_bound text names reference.first reference.after
        reference.qualifierFirst reference.qualifierAfter
      rw [found] at bounded
      exact ⟨by omega, bounded⟩

theorem binary_readsOnly {left right combined : Parsed} {operator : Nat} {allowed : Nat → Prop}
    (leftReads : left.expression.ReadsOnly allowed) (rightReads : right.expression.ReadsOnly allowed)
    (found : binary left right operator = some combined) : combined.expression.ReadsOnly allowed := by
  unfold binary at found
  repeat' first | split at found | (cases found <;> exact ⟨leftReads, rightReads⟩)

theorem binary_hasArray {left right combined : Parsed} {operator : Nat}
    (found : binary left right operator = some combined) :
    combined.expression.hasArray = (left.expression.hasArray || right.expression.hasArray) := by
  unfold binary at found
  repeat' first | split at found | (cases found <;> rfl)

theorem readsOnlyProperty (allowed : Nat → Prop) : Precedence.ClosedProperty (fun e => e.ReadsOnly allowed) where
  literal _ := trivial
  grouped _ found := found
  absolute _ found := found
  signed value sign found := by cases sign <;> exact found
  binary left right joined := binary_readsOnly left right joined

theorem noArrayReadsOnlyProperty (allowed : Nat → Prop) :
    Precedence.ClosedProperty (fun e => e.hasArray = false → e.ReadsOnly allowed) where
  literal _ _ := trivial
  grouped _ found := found
  absolute _ found := found
  signed value sign found := by cases sign <;> exact found
  binary left right joined missing := by
    rw [binary_hasArray joined] at missing
    have parts := Bool.or_eq_false_iff.mp missing
    exact binary_readsOnly (left parts.1) (right parts.2) joined

theorem syntax_readsOnly {text : Source} {names : Environment} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed}
    (parsed : SyntaxAt text names maskFirst maskAfter allowSign position value) :
    value.expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length) := by
  obtain ⟨depth, source⟩ := parsed
  exact Precedence.nestedDepth_preserves (readsOnlyProperty _)
    (fun _ _ _ _ _ atom => atom_readsOnly atom) depth () allowSign _ _ source

theorem arrays_syntax_noArray_readsOnly {text : Source} {names : Environment}
    {arrays : ArrayBindings.Metadata} {position maskFirst maskAfter : Nat} {allowSign : Bool} {value : Parsed}
    (parsed : ArraysSyntaxAt text names arrays maskFirst maskAfter allowSign position value)
    (absent : value.expression.hasArray = false) :
    value.expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length) := by
  obtain ⟨depth, source⟩ := parsed
  refine Precedence.nestedDepth_preserves (noArrayReadsOnlyProperty _) ?_ depth () allowSign _ _ source absent
  intro _ _ _ _ _ atom noArray
  cases atom with
  | ordinary named => exact atom_readsOnly named
  | indexed => contradiction

theorem sourceSyntax_noArray_readsOnly {text : Source} {names : Environment}
    {arrays : ArrayBindings.Metadata} {position maskFirst maskAfter : Nat} {allowSign : Bool} {value : Parsed}
    (parsed : sourceSyntaxAt text names arrays maskFirst maskAfter allowSign position value)
    (absent : value.expression.hasArray = false) :
    value.expression.ReadsOnly (fun index => 0 < index ∧ index ≤ names.length) := by
  cases arrays with
  | nil => exact syntax_readsOnly parsed
  | cons => exact arrays_syntax_noArray_readsOnly parsed absent

end Silver.ScalarExpression
