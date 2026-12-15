module

public import Silver.ScalarInitializerNativeArrayObjects
public import Silver.ScalarInitializerDeclarationObservations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeArrayModels
open Occurrence Predicate Compose SourceBridge NativeArrayValues
open ArrayBindings.InitializerCells

inductive Kind | integer | boolean

def Kind.model : Kind → String
  | .integer => "array_values_model"
  | .boolean => "boolean_array_values_model"

def Kind.boundsFormal : Kind → List String
  | .integer => expectedTokens "Component_Bounds : Scalars.Interval;"
  | .boolean => []

def Kind.boundsActual : Kind → List String
  | .integer => expectedTokens "Component_Bounds,"
  | .boolean => []

def Kind.readerDeclaration : Kind → List String
  | .integer => expectedTokens "Value : constant Scalar_Expressions.Expression_Result := Integer_Initializer (Text, Source_State, Position, Mask_First, Mask_After, Catalog);"
  | .boolean => expectedTokens "Value : constant Input_Result := Boolean_Initializer_Model (Text, Source_State, Position, Mask_First, Mask_After, Catalog);"

def Kind.cursor : Kind → List String
  | .integer => expectedTokens "Value.After"
  | .boolean => expectedTokens "Value.After"

def Kind.reject : Kind → List String
  | .integer => expectedTokens "Value.After = 0 or else Scalars.Is_Empty (Value.Bounds) or else Value.Bounds.Lower < Component_Bounds.Lower or else Value.Bounds.Upper > Component_Bounds.Upper"
  | .boolean => expectedTokens "Value.After = 0"

def Kind.cell : Kind → List String
  | .integer => expectedTokens "Value.Bounds"
  | .boolean => expectedTokens "(0, 0)"

def Kind.signature (k : Kind) := expectedTokens "(Text : String; Source_State, Result_State : Parser_State; Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;" ++
  k.boundsFormal ++ expectedTokens "Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog) return Parser_State"

def Kind.bodyTokens (k : Kind) := expectedTokens "if Position = 0 then Invalid_State elsif Parsed = Length then (Result_State with delta Position => Position) else" ++
  expectedTokens "(declare" ++ k.readerDeclaration ++ expectedTokens "begin (if" ++ k.reject ++ expectedTokens "then Invalid_State else" ++
  expectedTokens "(declare Next_State : constant Parser_State := Put_Array_Value (Result_State," ++ k.cell ++ expectedTokens ", Value.Reads);" ++
  expectedTokens "Next_Position : constant Literal_Position := (if Parsed + 1 < Length then Take_Token (Text," ++ k.cursor ++
  expectedTokens ", Comma) else" ++ k.cursor ++ expectedTokens "); begin" ++ [k.model] ++
  expectedTokens "(Text, Source_State, Next_State, Next_Position, Length, Parsed + 1," ++ k.boundsActual ++ expectedTokens "Mask_First, Mask_After, Catalog))))"

def putBody := expectedTokens "State with delta Direct_Uses => Names.With_Validity_Query (State.Direct_Uses, Reads.Queries_Validity), Direct_Callees => Packages.Union_Callees (State.Direct_Callees, Reads.Direct_Callees), Array_Names => (State.Array_Names with delta Used => State.Array_Names.Used + 1, Values =>" ++
  expectedTokens "(State.Array_Names.Values with delta State.Array_Names.Used + 1 => Value))"

structure Checked (tokens : List String) : Prop where
  putHeader : functionHeader "put_array_value" "is" tokens = some (expectedTokens "(State : Parser_State; Value : Scalars.Interval; Reads : Scalar_Expressions.Read_Effect) return Parser_State")
  putExpression : expressionDeclaration "put_array_value" tokens = some (putBody, expectedTokens "with Global => null, Pre => State.Array_Names.Used < Array_Bindings.Max_Elements")
  integerHeader : functionHeader Kind.integer.model "is" tokens = some Kind.integer.signature
  integerModel : expressionDeclaration Kind.integer.model tokens = some (Kind.integer.bodyTokens, [])
  booleanHeader : functionHeader Kind.boolean.model "is" tokens = some Kind.boolean.signature
  booleanModel : expressionDeclaration Kind.boolean.model tokens = some (Kind.boolean.bodyTokens, [])

/-- The Integer branch writes the inferred interval itself. The Boolean
branch writes the native placeholder pair. Both consume the full source
reader before exposing a projected component. -/
def integerValue (v : NativeInteger.Operand) (domain : Integer.Interval) : Option NativeArrayValues.Value :=
  if v.after = 0 ∨ v.bounds.isEmpty = true ∨ v.bounds.lower < domain.lower ∨ domain.upper < v.bounds.upper then none
  else some ⟨v.after, v.bounds, v.effects⟩

def booleanValue (after : Nat) (effects : DeclarationEffects) : Option NativeArrayValues.Value :=
  if after = 0 then none else some ⟨after, .singleton 0, effects⟩

def usable (v : NativeArrayValues.Value) : Option NativeArrayValues.Value := if v.after = 0 then none else some v

private theorem scan_step (text : Source) (read : Nat → Option NativeArrayValues.Value) (n p : Nat) (s : Pool)
    (positive : p ≠ 0) :
    scan text read (n + 1) p s = ((read p).bind usable).bind (fun v =>
      scan text read n (aggregateNext text v.after n) (s.put v.cell v.effects)) := by
  rw [scan, ite_eq_right positive]
  cases read p with
  | none => rfl
  | some v => by_cases bad : v.after = 0 <;> simp only [Option.bind_eq_bind, usable, Option.bind_some, bad, ↓reduceIte, Option.bind_none]

theorem scan_agrees_from {text : Source} {a b : Nat → Option NativeArrayValues.Value} {allowed : Nat → Prop}
    (same : ∀ p, allowed p → p ≠ 0 → (a p).bind usable = (b p).bind usable)
    (next : ∀ p v count, allowed p → p ≠ 0 → (b p).bind usable = some v → allowed (aggregateNext text v.after count))
    (n position : Nat) (s : Pool) (start : allowed position) :
    scan text a n position s = scan text b n position s := by
  induction n generalizing position s with
  | zero => rfl
  | succ n ih =>
    by_cases missing : position = 0
    · subst position; rw [scan, scan]; rfl
    · rw [scan_step _ _ _ _ _ missing, scan_step _ _ _ _ _ missing, same position start missing]
      cases parsed : (b position).bind usable with
      | none => rfl
      | some v => exact ih _ _ (next position v n start missing parsed)

theorem scan_agrees {text : Source} {a b : Nat → Option NativeArrayValues.Value}
    (same : ∀ p, (a p).bind usable = (b p).bind usable) (n position : Nat) (s : Pool) :
    scan text a n position s = scan text b n position s :=
  scan_agrees_from (allowed := fun _ => True) (fun p _ _ => same p) (fun _ _ _ _ _ _ => trivial) n position s trivial

/-- Each original grammar result bounds its own cursor. Taking the written
comma preserves this limit, including a missing delimiter returning zero.
The raw component reader is called only at a nonzero in-range cursor. -/
theorem scan_supplied {text : Source} {read : Nat → Option NativeArrayValues.Value} (g : Mixed.Grammar text α)
    (check : Component α → Option β) (encode : β → Integer.Interval) (effects : Component α → DeclarationEffects) (n position : Nat) (s : Pool)
    (start : position ≤ text.length + 1)
    (same : position ≠ 0 → ∀ p, position ≤ p → p ≤ text.length + 1 → (read p).bind usable = (supplied g check encode effects p).bind usable) :
    scan text read n position s = scan text (supplied g check encode effects) n position s := by
  let allowed := fun p => p ≤ text.length + 1 ∧ (p ≠ 0 → position ≠ 0 ∧ position ≤ p)
  apply scan_agrees_from (allowed := allowed) (fun p h active => same (h.2 active).1 p (h.2 active).2 h.1)
    _ n position s ⟨start, fun active => ⟨active, Nat.le_refl _⟩⟩
  intro p v count reached active parsed
  obtain ⟨w, source, used⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨value, found, next⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨bound, _, installed⟩ := Option.bind_eq_some_iff.mp next
  cases installed
  unfold usable at used
  split at used
  · contradiction
  · cases used
    have extent := g.bounds reached.1 ((g.recognizes reached.1).mp found)
    exact ⟨aggregateNext_bound text _ count extent.2, fun nonzero =>
      ⟨(reached.2 active).1, Nat.le_trans (reached.2 active).2
        (Nat.le_trans (Nat.le_of_lt extent.1) (aggregateNext_progress extent.2 nonzero))⟩⟩

private theorem integer_cell (after : Nat) (b d : Integer.Interval) (static : Bool) (effect : DeclarationEffects) :
    (integerValue ⟨after, b, static, effect⟩ d).bind usable =
      (((if !b.isEmpty && b.included d then some b else none) : Option Integer.Interval).bind
        (fun value => some ⟨after, value, effect⟩)).bind usable := by
  have good : (!b.isEmpty && b.included d) = true ↔
      ¬ (b.isEmpty = true ∨ b.lower < d.lower ∨ d.upper < b.upper) := by
    cases empty : b.isEmpty <;> simp [Integer.Interval.included, empty, Int.not_lt]
  by_cases accepted : (!b.isEmpty && b.included d) = true
  · rw [ite_eq_left accepted]
    have pass := good.mp accepted
    by_cases endZero : after = 0
    · simp [integerValue, usable, endZero]
    · rw [integerValue, ite_eq_right (not_or.mpr ⟨endZero, pass⟩)]
      rfl
  · rw [ite_eq_right accepted, integerValue, ite_eq_left (Or.inr (Classical.not_not.mp (fun h => accepted (good.mpr h))))]
    rfl

theorem integer_operand {text : Source} (g : Mixed.Grammar text IntegerOperand) (caller : Caller)
    (bodies : Bodies) (flow : Flow) (d : Integer.Interval) (p : Nat) :
    (integerValue (NativeInteger.Operand.fromSource caller (Mixed.checkInteger g caller bodies p flow)) d).bind usable =
      (supplied g (integerComponentCheck caller bodies flow d) id (componentEffects .integer) p).bind usable := by
  simp only [Mixed.checkInteger, supplied, integerComponentCheck, captureInteger, Option.bind_eq_bind]
  cases found : g.read p with
  | none => rfl
  | some v =>
    simp only [Option.bind_some, Component.term]
    cases bounds : v.value.term.infer (checkAt (expressionActualOps caller) v.value.entries bodies) flow with
    | none => rfl
    | some b =>
      exact integer_cell v.after b d (v.value.term.isStatic caller.analysis.static)
        (DeclarationEffects.ofSource (.integer v.value.term) v.value.entries)

theorem boolean_operand {text : Source} (g : Mixed.Grammar text BooleanOperand) (caller : Caller)
    (bodies : Bodies) (flow : Flow) (p : Nat) :
    (booleanValue (NativeBoolean.cursor (Mixed.checkBoolean g caller bodies p flow))
      (NativeBoolean.effects (Mixed.checkBoolean g caller bodies p flow))).bind usable =
      (supplied g (booleanComponentCheck caller bodies flow) (fun _ => .singleton 0) (componentEffects .boolean) p).bind usable := by
  simp only [Mixed.checkBoolean, supplied, booleanComponentCheck, Option.bind_eq_bind]
  cases found : g.read p with
  | none => rfl
  | some v =>
    cases observed : v.value.term.analyze caller (checkAt (expressionActualOps caller) v.value.entries bodies) flow with
    | none => simp only [Option.bind_some, Component.term, observed, Option.map_none, Option.bind_none]; rfl
    | some both =>
      by_cases empty : v.after = 0 <;>
        simp only [Option.bind_some, Component.term, observed, Option.map_some, pure, NativeBoolean.cursor, NativeBoolean.effects, componentEffects, booleanValue, usable,
          empty, ↓reduceIte, Option.bind_none]

end Silver.ScalarFunctions.Initializers.NativeArrayModels
