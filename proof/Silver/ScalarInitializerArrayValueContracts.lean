module

public import Silver.ScalarInitializerNativeArrayReads

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeArrayModels
open Compose SourceBridge NativeArrayValues

def Kind.executable : Kind → String
  | .integer => "array_values_at"
  | .boolean => "boolean_array_values_at"

def Kind.contractInputs (k : Kind) : List String :=
  expectedTokens "Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog)" ++
  (match k with | .integer => expectedTokens "and then Mask_After <= Text'Last + 1" | .boolean => []) ++
  expectedTokens "and then Valid_State (Text, Source_State) and then Valid_State (Text, Result_State)" ++
  expectedTokens "and then Position <= Text'Last + 1 and then Parsed <= Length" ++
  (match k with | .integer => [] | .boolean => expectedTokens "and then Valid_Name_State (Text, Mask_First, Mask_After)") ++
  expectedTokens "and then Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used" ++
  expectedTokens "and then Result_State.Array_Names.Used = Source_State.Array_Names.Used + Parsed"

def Kind.newCells (k : Kind) (result : String) : String :=
  let interval := result ++ ".Array_Names.Values (Slot)"
  match k with
  | .integer =>
    "not Scalars.Is_Empty (" ++ interval ++ ") and then " ++ interval ++ ".Lower >= Component_Bounds.Lower and then " ++
      interval ++ ".Upper <= Component_Bounds.Upper"
  | .boolean => interval ++ " = (0, 0)"

def Kind.runtimePost (k : Kind) (name : String) :=
  let r := name ++ "'Result"
  expectedTokens (
    "Valid_State (Text, " ++ r ++ ") and then (if " ++ r ++ ".Position /= 0 then " ++ r ++ ".Position >= Position" ++
    " and then " ++ r ++ " = (Result_State with delta Position => " ++ r ++ ".Position, Direct_Callees => " ++ r ++ ".Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, " ++ r ++ ".Direct_Uses (Names.Validity_Call)), Array_Names =>" ++
    " (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => " ++ r ++ ".Array_Names.Values))" ++
    " and then (for all Slot in 1 .. Result_State.Array_Names.Used => " ++ r ++ ".Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot))" ++
    " and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => " ++ k.newCells r ++ "))")

def Kind.modelContract (k : Kind) := k.signature ++ expectedTokens "with Ghost => Static, Global => null, Pre =>" ++
  k.contractInputs ++ expectedTokens ", Post =>" ++ k.runtimePost k.model ++ expectedTokens ", Subprogram_Variant => (Decreases => Length - Parsed)"

def Kind.executableContract (k : Kind) :=
  let result := [k.executable] ++ expectedTokens "'Result"
  let model := [k.model] ++ expectedTokens "(Text, Source_State, Result_State, Position, Length, Parsed," ++
    k.boundsActual ++ expectedTokens "Mask_First, Mask_After, Catalog)"
  k.signature ++ expectedTokens "with Global => null, Pre =>" ++ k.contractInputs ++ expectedTokens ", Post => (Runtime =>" ++
    k.runtimePost k.executable ++ expectedTokens ", Static =>" ++ result ++ ["="] ++ model ++ expectedTokens "and then Same_Parser_State (" ++
    result ++ [","] ++ model ++ [")", ")"]

structure Contracts (tokens : List String) : Prop where
  integerModel : functionHeader Kind.integer.model ";" tokens = some Kind.integer.modelContract
  integerExecutable : functionHeader Kind.integer.executable ";" tokens = some Kind.integer.executableContract
  booleanModel : functionHeader Kind.boolean.model ";" tokens = some Kind.boolean.modelContract
  booleanExecutable : functionHeader Kind.boolean.executable ";" tokens = some Kind.boolean.executableContract

/-- The executable worker writes Result, advances Parsed_Count and Current,
and checks a missing comma immediately. Ghost variables do not affect these
updates. The decreasing counter is Length - Parsed_Count. -/
def execute (text : Source) (read : Nat → Option NativeArrayValues.Value) : Nat → Nat → Pool → Option (Nat × Pool)
  | 0, current, result => if current = 0 then none else some (current, result)
  | n + 1, current, result => do
    if current = 0 then none else
      let value ← read current
      if value.after = 0 then none else
        let next := aggregateNext text value.after n
        if n ≠ 0 ∧ next = 0 then none else execute text read n next (result.put value.cell value.effects)

private theorem model_zero (text : Source) (read : Nat → Option NativeArrayValues.Value) (n : Nat) (pool : Pool) :
    scan text read n 0 pool = none := by cases n <;> rfl

/-- Both worker forms return the same cursor and the same complete interval
store, including when any component reader, separator or initial cursor fails. -/
theorem execute_model (text : Source) (read : Nat → Option NativeArrayValues.Value) (n p : Nat) (pool : Pool) :
    execute text read n p pool = scan text read n p pool := by
  induction n generalizing p pool with
  | zero => rfl
  | succ n ih =>
    simp only [execute, scan]
    by_cases initial : p = 0
    · simp only [initial, ↓reduceIte]
    · simp only [initial, ↓reduceIte]
      cases found : read p with
      | none => rfl
      | some v =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        split
        · rfl
        · split
          · rename_i missing
            simp only [missing.2, model_zero]
          · exact ih _ _

theorem boolean_execute_model (model : NativeArrayReads.ModelReader) (after : NativeBoolean.Reader)
    (text : Source) (s : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (first last : Nat) (catalog : Visibility.Catalog) (n p : Nat) (pool : Pool)
    (bounded : p ≤ text.length + 1)
    (cursor : ∀ q, q ≠ 0 → q ≤ text.length + 1 → (NativeArrayReads.booleanModel model text s cells q first last catalog).1 ≤ text.length + 1)
    (refines : ∀ q, q ≠ 0 → q ≤ text.length + 1 →
      after text (initializationContext s first last) q (booleanDeclarationFacts s) s.scalarNames.length cells catalog =
      model text (initializationContext s first last) q (booleanDeclarationFacts s) cells catalog) :
    execute text (fun q => let value := NativeArrayReads.booleanInitializer after text s cells q first last catalog
      booleanValue value.1 (DeclarationEffects.ofReads value.2)) n p pool =
      scan text (fun q => let value := NativeArrayReads.booleanModel model text s cells q first last catalog
        booleanValue value.1 (DeclarationEffects.ofReads value.2)) n p pool := by
  rw [execute_model]
  apply scan_agrees_from (allowed := fun q => q ≤ text.length + 1) _ _ _ _ _ bounded
  · intro q h positive
    rw [NativeArrayReads.boolean_refines (refines q positive h)]
  · intro q v count h positive accepted
    let finish := NativeArrayReads.booleanModel model text s cells q first last catalog
    change (booleanValue finish.1 (DeclarationEffects.ofReads finish.2)).bind usable = some v at accepted
    by_cases failed : finish.1 = 0
    · simp [booleanValue, failed] at accepted
    · simp [booleanValue, usable, failed] at accepted
      cases accepted
      exact aggregateNext_bound text finish.1 count (cursor q positive h)

/-- The two quantified postconditions on cells follow from the actual
single-slot writes. Earlier slots retain their exact intervals, regardless of
their contents, and each new slot satisfies the component reader's property. -/
theorem scan_cells (text : Source) (read : Nat → Option NativeArrayValues.Value) (allowed : Integer.Interval → Prop)
    (operand : ∀ p v, read p = some v → v.after ≠ 0 → allowed v.cell)
    (n p : Nat) (pool : Pool) {finish : Nat} {out : Pool}
    (success : scan text read n p pool = some (finish, out)) :
    out.used = pool.used + n ∧ (∀ slot, slot ≤ pool.used → out.cells slot = pool.cells slot) ∧
    ∀ slot, pool.used < slot → slot ≤ out.used → allowed (out.cells slot) := by
  induction n generalizing p pool with
  | zero =>
    rw [scan] at success
    split at success
    · contradiction
    · cases success
      exact ⟨rfl, fun _ _ => rfl, fun _ lo hi => False.elim (Nat.not_lt_of_ge hi lo)⟩
  | succ n ih =>
    rw [scan] at success
    split at success
    · contradiction
    · obtain ⟨v, selected, next⟩ := Option.bind_eq_some_iff.mp success
      split at next
      · contradiction
      · rename_i nonzero
        obtain ⟨used, prior, fresh⟩ := ih _ _ next
        have count : (pool.put v.cell v.effects).used = pool.used + 1 := rfl
        refine ⟨by rw [count] at used; omega, ?_, ?_⟩
        · intro slot h
          rw [prior slot (by rw [count]; omega)]
          simp only [Pool.put, Integer.put, ite_eq_right (show slot ≠ pool.used + 1 by omega)]
        · intro slot low high
          by_cases first : slot = pool.used + 1
          · rw [prior slot (by rw [count]; omega)]
            simpa only [Pool.put, Integer.put, ite_eq_left first] using operand p v selected nonzero
          · exact fresh slot (by rw [count]; omega) high

end Silver.ScalarFunctions.Initializers.NativeArrayModels
