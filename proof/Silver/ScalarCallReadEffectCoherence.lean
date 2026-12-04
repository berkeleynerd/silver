module

public import Silver.ScalarCallReadEffectFrames

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.ReadEffects
open ScalarReadEffects PackageBindings Initializers

/-- For a watched private scalar, the alias flag and the dependency mask name
one and the same original declaration, including through nested call actuals. -/
def Coherent (ctx : Context) (effect : ReadEffect) : Prop :=
  effect.watchedObject = effect.stateReads.get (privateStateOf ctx.catalog.library ctx.watch)

section Coherence
variable (ctx : Context) (capacity : ctx.catalog.library.states.length ≤ maxStates)
  (present : privateStateOf ctx.catalog.library ctx.watch ≠ 0)
include capacity present

private theorem empty_coherent : Coherent ctx noReads := by
  exact (noReads_bit _ (Nat.pos_of_ne_zero present)
    (Nat.le_trans (privateStateOf_spec ctx.catalog.library ctx.watch).1 capacity)).symm

private theorem joined_coherent {a b : ReadEffect} (first : Coherent ctx a) (second : Coherent ctx b) :
    Coherent ctx (unionReads a b) := unionReads_coherent capacity present a b first second

private theorem collected_coherent (effects : List ReadEffect) (each : ∀ effect ∈ effects, Coherent ctx effect) :
    Coherent ctx (collectReads effects) := by
  induction effects with
  | nil => exact empty_coherent ctx capacity present
  | cons head tail ih =>
      exact joined_coherent ctx capacity present (each head List.mem_cons_self)
        (ih (fun effect member => each effect (List.mem_cons_of_mem _ member)))

variable (enabled : ctx.packageReads)
include enabled

private theorem binding_coherent (definition : NameSpan) (kind : ScalarKind) (qualified : Bool) :
    Coherent ctx (bindingRead ctx definition kind qualified) := by
  rcases enabled with role | role
  all_goals
    simp only [bindingRead, role, Coherent]
    exact objectRead_coherent capacity ctx.watch definition kind qualified present

private theorem scalar_coherent (slot : Nat) : Coherent ctx (scalarRead ctx slot) := by
  unfold scalarRead
  split
  · exact binding_coherent ctx capacity present enabled _ _ _
  · exact empty_coherent ctx capacity present

private theorem boolean_coherent (slot : Nat) : Coherent ctx (booleanRead ctx slot) := by
  unfold booleanRead
  split
  · exact binding_coherent ctx capacity present enabled _ _ _
  · exact empty_coherent ctx capacity present

omit enabled in
private theorem callee_coherent (key : Key) : Coherent ctx (calleeRead ctx key) := by
  cases kind : key.callee with
  | localFunction => simpa only [calleeRead, kind] using empty_coherent ctx capacity present
  | packageFunction identity =>
      simpa only [Coherent, calleeRead, kind, calleeReads] using
        calleeReads_coherent ctx.watch (ctx.catalog.library.routineAt identity).mayRead present

theorem integerExisting_coherent (term : Integer.Expr) : Coherent ctx (integerExisting ctx term) := by
  induction term with
  | literal | snapshot => exact empty_coherent ctx capacity present
  | name slot => exact scalar_coherent ctx capacity present enabled slot
  | indexed _ _ ih | positive _ ih | negative _ ih | absolute _ ih | parenthesized _ ih => exact ih
  | add _ _ ihl ihr | subtract _ _ ihl ihr | multiply _ _ ihl ihr | divide _ _ ihl ihr | modulo _ _ ihl ihr | remainder _ _ ihl ihr =>
      exact joined_coherent ctx capacity present ihl ihr

theorem characterExisting_coherent (term : Character.Expr) : Coherent ctx (characterExisting ctx term) := by
  induction term with
  | literal | reference => exact empty_coherent ctx capacity present
  | indexed _ _ index => exact integerExisting_coherent ctx capacity present enabled index
  | parenthesized _ ih => exact ih

theorem stringExisting_coherent (term : Bindings.Value) : Coherent ctx (stringExisting ctx term) := by
  cases term with
  | literal | reference | argument => exact empty_coherent ctx capacity present
  | image term => exact integerExisting_coherent ctx capacity present enabled term
  | slice _ _ a b =>
      exact joined_coherent ctx capacity present
        (integerExisting_coherent ctx capacity present enabled a) (integerExisting_coherent ctx capacity present enabled b)
  | character term => exact characterExisting_coherent ctx capacity present enabled term
  | replace _ _ index replacement =>
      exact joined_coherent ctx capacity present
        (integerExisting_coherent ctx capacity present enabled index) (characterExisting_coherent ctx capacity present enabled replacement)

theorem conditionExisting_coherent (term : Predicate.Condition) : Coherent ctx (conditionExisting ctx term) := by
  induction term with
  | inputValid | booleanLiteral | lengthCompare => exact empty_coherent ctx capacity present
  | booleanName slot => exact boolean_coherent ctx capacity present enabled slot
  | booleanArrayRead _ index => exact integerExisting_coherent ctx capacity present enabled index
  | stringCompare _ a b =>
      apply joined_coherent ctx capacity present
      all_goals
        apply collected_coherent ctx capacity present
        intro effect member
        obtain ⟨term, _, rfl⟩ := List.mem_map.mp member
        exact stringExisting_coherent ctx capacity present enabled term
  | scalarCompare _ a b =>
      exact joined_coherent ctx capacity present
        (integerExisting_coherent ctx capacity present enabled a) (integerExisting_coherent ctx capacity present enabled b)
  | characterCompare _ a b =>
      exact joined_coherent ctx capacity present
        (characterExisting_coherent ctx capacity present enabled a) (characterExisting_coherent ctx capacity present enabled b)
  | parenthesized _ ih | negated _ ih => exact ih
  | andThen _ _ ihl ihr | orElse _ _ ihl ihr | eager _ _ _ ihl ihr | booleanCompare _ _ _ ihl ihr =>
      exact joined_coherent ctx capacity present ihl ihr

theorem integer_coherent (term : IntegerOperand) : Coherent ctx (integer ctx term) := by
  induction term with
  | existing term => exact integerExisting_coherent ctx capacity present enabled term
  | call key => exact callee_coherent ctx capacity present key
  | indexed _ _ ih | unary _ _ ih => exact ih
  | binary _ _ _ ihl ihr => exact joined_coherent ctx capacity present ihl ihr

theorem text_coherent (term : TextTerm) : Coherent ctx (text ctx term) := by
  induction term with
  | literal | reference | argument => exact empty_coherent ctx capacity present
  | image term | characterAt _ term => exact integer_coherent ctx capacity present enabled term
  | slice _ a b =>
      exact joined_coherent ctx capacity present
        (integer_coherent ctx capacity present enabled a) (integer_coherent ctx capacity present enabled b)
  | concatenate _ _ ihl ihr => exact joined_coherent ctx capacity present ihl ihr

theorem boolean_coherent_mixed (term : BooleanOperand) : Coherent ctx (boolean ctx term) := by
  induction term with
  | existing term => exact conditionExisting_coherent ctx capacity present enabled term
  | call key => exact callee_coherent ctx capacity present key
  | scalarCompare _ a b =>
      exact joined_coherent ctx capacity present
        (integer_coherent ctx capacity present enabled a) (integer_coherent ctx capacity present enabled b)
  | textCompare relation =>
      exact joined_coherent ctx capacity present
        (text_coherent ctx capacity present enabled relation.left) (text_coherent ctx capacity present enabled relation.right)
  | indexed _ index => exact integer_coherent ctx capacity present enabled index
  | grouped _ ih | negated _ ih => exact ih
  | shortCircuit _ _ _ ihl ihr | eager _ _ _ ihl ihr => exact joined_coherent ctx capacity present ihl ihr

theorem actual_coherent (term : ExpressionActual) : Coherent ctx (actual ctx term) := by
  cases term with
  | integer term => exact integer_coherent ctx capacity present enabled term
  | boolean term => exact boolean_coherent_mixed ctx capacity present enabled term
  | array => exact empty_coherent ctx capacity present

theorem complete_coherent (term : ExpressionActual) (entries : List (Entry ExpressionActual)) :
    Coherent ctx (complete ctx term entries) := by
  apply joined_coherent ctx capacity present (actual_coherent ctx capacity present enabled term)
  apply collected_coherent ctx capacity present
  intro effect member
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
  apply collected_coherent ctx capacity present
  intro effect member
  obtain ⟨arg, _, rfl⟩ := List.mem_map.mp member
  exact actual_coherent ctx capacity present enabled arg.2.value

end Coherence
end Silver.ScalarFunctions.Occurrence.ReadEffects
