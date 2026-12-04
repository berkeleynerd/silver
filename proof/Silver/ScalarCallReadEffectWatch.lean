module

public import Silver.ScalarCallReadEffectCoherence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.ReadEffects
open ScalarReadEffects PackageBindings Initializers

set_option maxRecDepth 4096

private theorem unionCongr {a b c d : ReadEffect} (first : a.withoutWatch = b.withoutWatch)
    (second : c.withoutWatch = d.withoutWatch) :
    (unionReads a c).withoutWatch = (unionReads b d).withoutWatch := by
  rw [withoutWatch_union, withoutWatch_union, first, second]

/-- The watch is an alias query; changing it cannot alter dependency discovery.
This theorem is over arbitrary represented metadata and caller roles. -/
theorem bindingRead_watch (ctx : Context) (watch : WatchedObject) (definition : NameSpan)
    (kind : ScalarKind) (qualified : Bool) :
    (bindingRead {ctx with watch} definition kind qualified).withoutWatch =
      (bindingRead ctx definition kind qualified).withoutWatch := by
  cases role : ctx.catalog.role <;> simp only [bindingRead, role]
  all_goals first | rfl | cases qualified <;> rfl

theorem scalarRead_watch (ctx : Context) (watch : WatchedObject) (slot : Nat) :
    (scalarRead {ctx with watch} slot).withoutWatch = (scalarRead ctx slot).withoutWatch := by
  unfold scalarRead
  split
  · exact bindingRead_watch ctx watch _ _ _
  · rfl

theorem booleanRead_watch (ctx : Context) (watch : WatchedObject) (slot : Nat) :
    (booleanRead {ctx with watch} slot).withoutWatch = (booleanRead ctx slot).withoutWatch := by
  unfold booleanRead
  split
  · exact bindingRead_watch ctx watch _ _ _
  · rfl

theorem calleeRead_watch (ctx : Context) (watch : WatchedObject) (key : Key) :
    (calleeRead {ctx with watch} key).withoutWatch = (calleeRead ctx key).withoutWatch := by
  cases kind : key.callee <;> simp only [calleeRead, kind, calleeReads, ReadEffect.withoutWatch]

private theorem collect_map_unwatched {f g : α → ReadEffect} (items : List α)
    (same : ∀ item ∈ items, (f item).withoutWatch = (g item).withoutWatch) :
    (collectReads (items.map f)).withoutWatch = (collectReads (items.map g)).withoutWatch := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      exact unionCongr (same head List.mem_cons_self)
        (ih (fun item member => same item (List.mem_cons_of_mem _ member)))

theorem integerExisting_watch (ctx : Context) (watch : WatchedObject) (term : Integer.Expr) :
    (integerExisting {ctx with watch} term).withoutWatch = (integerExisting ctx term).withoutWatch := by
  induction term with
  | literal | snapshot => rfl
  | name slot => exact scalarRead_watch ctx watch slot
  | indexed _ _ ih | positive _ ih | negative _ ih | absolute _ ih | parenthesized _ ih => exact ih
  | add _ _ ihl ihr | subtract _ _ ihl ihr | multiply _ _ ihl ihr | divide _ _ ihl ihr | modulo _ _ ihl ihr | remainder _ _ ihl ihr =>
      exact unionCongr ihl ihr

theorem characterExisting_watch (ctx : Context) (watch : WatchedObject) (term : Character.Expr) :
    (characterExisting {ctx with watch} term).withoutWatch = (characterExisting ctx term).withoutWatch := by
  induction term with
  | literal | reference => rfl
  | indexed _ _ index => exact integerExisting_watch ctx watch index
  | parenthesized _ ih => exact ih

theorem stringExisting_watch (ctx : Context) (watch : WatchedObject) (term : Bindings.Value) :
    (stringExisting {ctx with watch} term).withoutWatch = (stringExisting ctx term).withoutWatch := by
  cases term with
  | literal | reference | argument => rfl
  | image term => exact integerExisting_watch ctx watch term
  | slice _ _ a b => exact unionCongr (integerExisting_watch ctx watch a) (integerExisting_watch ctx watch b)
  | character term => exact characterExisting_watch ctx watch term
  | replace _ _ index replacement =>
      exact unionCongr (integerExisting_watch ctx watch index) (characterExisting_watch ctx watch replacement)

theorem conditionExisting_watch (ctx : Context) (watch : WatchedObject) (term : Predicate.Condition) :
    (conditionExisting {ctx with watch} term).withoutWatch = (conditionExisting ctx term).withoutWatch := by
  induction term with
  | inputValid | booleanLiteral | lengthCompare => rfl
  | booleanName slot => exact booleanRead_watch ctx watch slot
  | booleanArrayRead _ index => exact integerExisting_watch ctx watch index
  | stringCompare _ a b =>
      exact unionCongr
        (collect_map_unwatched a (fun term _ => stringExisting_watch ctx watch term))
        (collect_map_unwatched b (fun term _ => stringExisting_watch ctx watch term))
  | scalarCompare _ a b => exact unionCongr (integerExisting_watch ctx watch a) (integerExisting_watch ctx watch b)
  | characterCompare _ a b => exact unionCongr (characterExisting_watch ctx watch a) (characterExisting_watch ctx watch b)
  | parenthesized _ ih | negated _ ih => exact ih
  | andThen _ _ ihl ihr | orElse _ _ ihl ihr | eager _ _ _ ihl ihr | booleanCompare _ _ _ ihl ihr => exact unionCongr ihl ihr

theorem integer_watch (ctx : Context) (watch : WatchedObject) (term : IntegerOperand) :
    (integer {ctx with watch} term).withoutWatch = (integer ctx term).withoutWatch := by
  induction term with
  | existing term => exact integerExisting_watch ctx watch term
  | call key => exact calleeRead_watch ctx watch key
  | indexed _ _ ih | unary _ _ ih => exact ih
  | binary _ _ _ ihl ihr => exact unionCongr ihl ihr

theorem text_watch (ctx : Context) (watch : WatchedObject) (term : TextTerm) :
    (text {ctx with watch} term).withoutWatch = (text ctx term).withoutWatch := by
  induction term with
  | literal | reference | argument => rfl
  | image term | characterAt _ term => exact integer_watch ctx watch term
  | slice _ a b => exact unionCongr (integer_watch ctx watch a) (integer_watch ctx watch b)
  | concatenate _ _ ihl ihr => exact unionCongr ihl ihr

theorem boolean_watch (ctx : Context) (watch : WatchedObject) (term : BooleanOperand) :
    (boolean {ctx with watch} term).withoutWatch = (boolean ctx term).withoutWatch := by
  induction term with
  | existing term => exact conditionExisting_watch ctx watch term
  | call key => exact calleeRead_watch ctx watch key
  | scalarCompare _ a b => exact unionCongr (integer_watch ctx watch a) (integer_watch ctx watch b)
  | textCompare relation => exact unionCongr (text_watch ctx watch relation.left) (text_watch ctx watch relation.right)
  | indexed _ index => exact integer_watch ctx watch index
  | grouped _ ih | negated _ ih => exact ih
  | shortCircuit _ _ _ ihl ihr | eager _ _ _ ihl ihr => exact unionCongr ihl ihr

theorem actual_watch (ctx : Context) (watch : WatchedObject) (term : ExpressionActual) :
    (actual {ctx with watch} term).withoutWatch = (actual ctx term).withoutWatch := by
  cases term with
  | integer term => exact integer_watch ctx watch term
  | boolean term => exact boolean_watch ctx watch term
  | array => rfl

theorem complete_unwatched (ctx : Context) (watch : WatchedObject)
    (term : ExpressionActual) (entries : List (Entry ExpressionActual)) :
    (complete {ctx with watch} term entries).withoutWatch = (complete ctx term entries).withoutWatch := by
  apply unionCongr (actual_watch ctx watch term)
  apply collect_map_unwatched entries
  intro entry _
  apply collect_map_unwatched entry.written
  intro arg _
  exact actual_watch ctx watch arg.2.value

theorem complete_watch (ctx : Context) (watch : WatchedObject)
    (term : ExpressionActual) (entries : List (Entry ExpressionActual)) :
    (complete {ctx with watch} term entries).stateReads = (complete ctx term entries).stateReads := by
  have bits := congrArg ReadEffect.stateReads (complete_unwatched ctx watch term entries)
  exact bits

/-- The native private-state alias check consults the ordinary, unwatched
input's mask. The watched query observes that same mask at the original private
declaration's identity; it cannot change dependency discovery. -/
theorem complete_watched_eq_unwatched (ctx : Context) (watch : WatchedObject)
    (capacity : ctx.catalog.library.states.length ≤ maxStates)
    (present : privateStateOf ctx.catalog.library watch ≠ 0)
    (enabled : ctx.packageReads)
    (term : ExpressionActual) (entries : List (Entry ExpressionActual)) :
    (complete {ctx with watch} term entries).watchedObject =
      (complete {ctx with watch := none} term entries).stateReads.get
        (privateStateOf ctx.catalog.library watch) := by
  calc
    _ = (complete {ctx with watch} term entries).stateReads.get
        (privateStateOf ctx.catalog.library watch) :=
      complete_coherent {ctx with watch} capacity present enabled term entries
    _ = _ := congrArg (fun states : StateSet => states.get
      (privateStateOf ctx.catalog.library watch))
      (complete_watch {ctx with watch := none} watch term entries)

end Silver.ScalarFunctions.Occurrence.ReadEffects
