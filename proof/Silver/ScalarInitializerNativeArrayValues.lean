module

public import Silver.ScalarInitializerSourceArrays

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeArrayValues
open Occurrence Predicate Compose ArrayBindings.InitializerCells

/-- Control metadata and the current physical interval array are distinct
projections of the same Parser_State. Each component updates one physical
slot, the allocation cursor, validity use, and the set of resolved callees. -/
structure Pool where
  used : Nat
  cells : Storage
  queriesValidity : Bool
  directCallees : PackageBindings.RoutineSet

def Pool.put (p : Pool) (v : Integer.Interval) (effect : DeclarationEffects) : Pool :=
  ⟨p.used + 1, Integer.put p.cells (p.used + 1) v, p.queriesValidity || effect.queriesValidity,
    DeclarationEffects.accumulate p.directCallees effect⟩

def Pool.segment (p : Pool) (values : List Integer.Interval) (effects : List DeclarationEffects) : Pool :=
  ⟨p.used + values.length, install p.cells p.used values, p.queriesValidity || effects.any DeclarationEffects.queriesValidity,
    effects.foldl DeclarationEffects.accumulate p.directCallees⟩

private theorem Pool.segment_empty (p : Pool) : p.segment [] [] = p := by
  cases p with
  | mk used cells queries callees =>
    have same : install cells used [] = cells := by
      funext slot
      exact install_outside cells used [] (by simp only [List.length_nil, Nat.add_zero]; omega)
    simp only [Pool.segment, List.length_nil, List.any_nil, List.foldl_nil, Nat.add_zero, same, Bool.or_false]

private theorem Pool.segment_snoc (p : Pool) (items : List Integer.Interval) (effects : List DeclarationEffects)
    (v : Integer.Interval) (e : DeclarationEffects) :
    (p.segment items effects).put v e = p.segment (items ++ [v]) (effects ++ [e]) := by
  unfold Pool.put Pool.segment
  rw [install_append_cell]
  simp only [List.length_append, List.length_singleton, List.any_append, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr 1
  rw [show p.used + items.length + 1 = p.used + 1 + items.length by omega]

theorem Pool.writes (p : Pool) (items : List (Integer.Interval × DeclarationEffects)) :
    items.foldl (fun pool item => pool.put item.1 item.2) p =
      p.segment (items.map Prod.fst) (items.map Prod.snd) := by
  have suffix (tail prior : List (Integer.Interval × DeclarationEffects)) :
      tail.foldl (fun pool item => pool.put item.1 item.2)
        (p.segment (prior.map Prod.fst) (prior.map Prod.snd)) =
          p.segment ((prior ++ tail).map Prod.fst) ((prior ++ tail).map Prod.snd) := by
    induction tail generalizing prior with
    | nil => simp only [List.foldl_nil, List.append_nil]
    | cons v rest ih =>
      rw [List.foldl_cons, Pool.segment_snoc]
      have step := ih (prior ++ [v])
      simpa only [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append] using step
  simpa only [List.map_nil, Pool.segment_empty, List.nil_append] using suffix items []

/-- Each write installs the complete source effect, even if the incoming
operation set or routine set was already populated. -/
theorem Pool.put_observations (p : Pool) (uses : Names.OperationSet)
    (value : Integer.Interval) (effect : DeclarationEffects) :
    bindingUses uses (p.put value effect).queriesValidity =
      bindingUses (bindingUses uses p.queriesValidity) effect.queriesValidity := by
  simp [Pool.put, bindingUses_eq, Names.OperationSet.withValidityQuery,
    Names.OperationSet.set, Names.OperationSet.ofFunction, Names.OperationSet.get, Bool.or_assoc]

theorem Pool.put_callees (p : Pool) (value : Integer.Interval) (effect : DeclarationEffects) :
    (p.put value effect).directCallees = PackageBindings.unionCallees p.directCallees effect.directCallees := rfl

/-- All other incoming operation bits are retained exactly. -/
theorem Pool.observations_pointwise (p : Pool) (uses : Names.OperationSet) (op : Names.Operation) :
    (bindingUses uses p.queriesValidity).get op =
      (uses.get op || (decide (op = .validity) && p.queriesValidity)) := by
  rw [bindingUses_eq]
  cases op <;> simp [Names.OperationSet.withValidityQuery, Names.OperationSet.set,
    Names.OperationSet.ofFunction, Names.OperationSet.get]

/-- A later non-query component cannot erase a preceding query. -/
theorem Pool.query_then_nonquery (p : Pool) (first second : Integer.Interval) (a b : PackageBindings.RoutineSet) :
    ((p.put first ⟨true, a⟩).put second ⟨false, b⟩).queriesValidity = true := by
  simp [Pool.put]

/-- A query after ordinary components is retained too; neither case assumes
an initially empty operation set. -/
theorem Pool.nonquery_then_query (p : Pool) (first second : Integer.Interval) (a b : PackageBindings.RoutineSet) :
    ((p.put first ⟨false, a⟩).put second ⟨true, b⟩).queriesValidity = true := by
  simp [Pool.put]

theorem Pool.no_queries_preserves (p : Pool) (first second : Integer.Interval) (a b : PackageBindings.RoutineSet) :
    ((p.put first ⟨false, a⟩).put second ⟨false, b⟩).queriesValidity = p.queriesValidity := by
  simp [Pool.put]

structure Value where
  after : Nat
  cell : Integer.Interval
  effects : DeclarationEffects

def supplied {text : Source} (g : Mixed.Grammar text α) (check : Component α → Option β) (encode : β → Integer.Interval)
    (effects : Component α → DeclarationEffects) (position : Nat) : Option Value := do
  let parsed ← g.read position
  let checked ← check ⟨position, parsed⟩
  return ⟨parsed.after, encode checked, effects ⟨position, parsed⟩⟩

/-- Array_Values_Model and Boolean_Array_Values_Model share this outer
recursion. Their operand readers close over Source_State. Only Result_State
changes at Put_Array_Value. Zero is tested before the Parsed = Length case. -/
def scan (text : Source) (read : Nat → Option Value) : Nat → Nat → Pool → Option (Nat × Pool)
  | 0, position, result => if position = 0 then none else some (position, result)
  | count + 1, position, result => do
    if position = 0 then none else
      let v ← read position
      if v.after = 0 then none else
        scan text read count (aggregateNext text v.after count) (result.put v.cell v.effects)

private theorem read_zero {text : Source} (g : Mixed.Grammar text α) (check : Component α → Option β) (n : Nat) :
    readAggregateValues g check n 0 = none := by
  cases n <;> simp only [readAggregateValues, ↓reduceIte]

private theorem next_zero (text : Source) (n : Nat) : aggregateNext text 0 n = 0 := by
  unfold aggregateNext
  split <;> rfl

/-- A successful or failed native component loop and the original aggregate
reading agree at every partial suffix. On success, the pool contains each
checked interval in written order and preserves its previous cells. -/
theorem scan_source {text : Source} (g : Mixed.Grammar text α) (check : Component α → Option β)
    (encode : β → Integer.Interval) (effects : Component α → DeclarationEffects) (n position : Nat) (pool : Pool) :
    scan text (supplied g check encode effects) n position pool =
      (readAggregateValues g check n position).map (fun out =>
        (out.after, (out.rows.map (fun r => (encode r.2, effects r.1))).foldl (fun p v => p.put v.1 v.2) pool)) := by
  induction n generalizing position pool with
  | zero =>
    simp only [scan, readAggregateValues]
    split <;> rfl
  | succ n ih =>
    by_cases missing : position = 0
    · subst position
      simp only [scan, read_zero, ↓reduceIte, Option.map_none]
    · simp only [scan, readAggregateValues, missing, ↓reduceIte, supplied, Option.bind_eq_bind, Option.bind_assoc]
      cases parsed : g.read position with
      | none => rfl
      | some v =>
        cases checked : check ⟨position, v⟩ with
        | none =>
          simp only [Option.bind_some, checked, Option.bind_none, Option.map_none]
        | some value =>
          simp only [Option.bind_some, checked, pure]
          by_cases invalid : v.after = 0
          · simp only [invalid, ↓reduceIte, next_zero, read_zero, Option.bind_none, Option.map_none]
          · rw [ite_eq_right invalid, ih]
            cases readAggregateValues g check n (aggregateNext text v.after n) <;> rfl

theorem physical {text : Source} (g : Mixed.Grammar text α) (check : Component α → Option β)
    (encode : β → Integer.Interval) (effects : Component α → DeclarationEffects) (n position : Nat) (pool : Pool) :
    scan text (supplied g check encode effects) n position pool =
      (readAggregateValues g check n position).map (fun out =>
        (out.after, pool.segment (out.rows.map (fun r => encode r.2)) (out.rows.map (fun r => effects r.1)))) := by
  rw [scan_source]
  cases readAggregateValues g check n position with
  | none => rfl
  | some out => simp only [Option.map_some, Pool.writes, List.map_map, List.any_map, Function.comp_def]

end Silver.ScalarFunctions.Initializers.NativeArrayValues
