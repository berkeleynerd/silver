module

public import Silver.ScalarInitializerSourceArrays

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeArrayValues
open Occurrence Predicate Compose ArrayBindings.InitializerCells

/-- Control metadata and the current physical interval array are distinct
projections of the same Parser_State. Each component updates one physical
slot, the allocation cursor and the accumulated validity observation. -/
structure Pool where
  used : Nat
  cells : Storage
  queriesValidity : Bool

def Pool.put (p : Pool) (v : Integer.Interval) (queries : Bool) : Pool :=
  ⟨p.used + 1, Integer.put p.cells (p.used + 1) v, p.queriesValidity || queries⟩

def Pool.segment (p : Pool) (values : List Integer.Interval) (queries : Bool) : Pool :=
  ⟨p.used + values.length, install p.cells p.used values, p.queriesValidity || queries⟩

private theorem Pool.segment_empty (p : Pool) : p.segment [] false = p := by
  cases p with
  | mk used cells queries =>
    have same : install cells used [] = cells := by
      funext slot
      exact install_outside cells used [] (by simp only [List.length_nil, Nat.add_zero]; omega)
    simp only [Pool.segment, List.length_nil, Nat.add_zero, same, Bool.or_false]

private theorem Pool.segment_snoc (p : Pool) (items : List Integer.Interval) (queries : Bool)
    (v : Integer.Interval) (queried : Bool) :
    (p.segment items queries).put v queried = p.segment (items ++ [v]) (queries || queried) := by
  unfold Pool.put Pool.segment
  rw [install_append_cell]
  simp only [List.length_append, List.length_singleton, Bool.or_assoc]
  congr 1
  rw [show p.used + items.length + 1 = p.used + 1 + items.length by omega]

theorem Pool.writes (p : Pool) (items : List (Integer.Interval × Bool)) :
    items.foldl (fun pool item => pool.put item.1 item.2) p =
      p.segment (items.map Prod.fst) (items.any Prod.snd) := by
  have suffix (tail prior : List (Integer.Interval × Bool)) :
      tail.foldl (fun pool item => pool.put item.1 item.2)
        (p.segment (prior.map Prod.fst) (prior.any Prod.snd)) =
          p.segment ((prior ++ tail).map Prod.fst) ((prior ++ tail).any Prod.snd) := by
    induction tail generalizing prior with
    | nil => simp only [List.foldl_nil, List.append_nil]
    | cons v rest ih =>
      rw [List.foldl_cons, Pool.segment_snoc]
      have step := ih (prior ++ [v])
      simpa only [List.map_append, List.map_singleton, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false, List.append_assoc, List.singleton_append] using step
  simpa only [List.map_nil, List.any_nil, Pool.segment_empty, List.nil_append] using suffix items []

/-- Accumulating the query bit implements the native operation-set update
at every write, even when the incoming set already records a query. -/
theorem Pool.put_observations (p : Pool) (uses : Names.OperationSet)
    (value : Integer.Interval) (queried : Bool) :
    bindingUses uses (p.put value queried).queriesValidity =
      bindingUses (bindingUses uses p.queriesValidity) queried := by
  simp only [Pool.put, bindingUses_eq, Names.OperationSet.withValidityQuery,
    Names.OperationSet.set, Names.OperationSet.ofFunction, Names.OperationSet.get,
    ↓reduceIte, Bool.or_assoc]

/-- All other incoming operation bits are retained exactly. -/
theorem Pool.observations_pointwise (p : Pool) (uses : Names.OperationSet) (op : Names.Operation) :
    (bindingUses uses p.queriesValidity).get op =
      (uses.get op || (decide (op = .validity) && p.queriesValidity)) := by
  rw [bindingUses_eq]
  cases op <;> simp [Names.OperationSet.withValidityQuery, Names.OperationSet.set,
    Names.OperationSet.ofFunction, Names.OperationSet.get]

/-- A later non-query component cannot erase a preceding query. -/
theorem Pool.query_then_nonquery (p : Pool) (first second : Integer.Interval) :
    ((p.put first true).put second false).queriesValidity = true := by
  simp [Pool.put]

/-- A query after ordinary components is retained too; neither case assumes
an initially empty operation set. -/
theorem Pool.nonquery_then_query (p : Pool) (first second : Integer.Interval) :
    ((p.put first false).put second true).queriesValidity = true := by
  simp [Pool.put]

theorem Pool.no_queries_preserves (p : Pool) (first second : Integer.Interval) :
    ((p.put first false).put second false).queriesValidity = p.queriesValidity := by
  simp [Pool.put]

structure Value where
  after : Nat
  cell : Integer.Interval
  queriesValidity : Bool

def supplied {text : Source} (g : Mixed.Grammar text α) (check : Component α → Option β) (encode : β → Integer.Interval)
    (queries : Component α → Bool) (position : Nat) : Option Value := do
  let parsed ← g.read position
  let checked ← check ⟨position, parsed⟩
  return ⟨parsed.after, encode checked, queries ⟨position, parsed⟩⟩

/-- Array_Values_Model and Boolean_Array_Values_Model share this outer
recursion. Their operand readers close over Source_State. Only Result_State
changes at Put_Array_Value. Zero is tested before the Parsed = Length case. -/
def scan (text : Source) (read : Nat → Option Value) : Nat → Nat → Pool → Option (Nat × Pool)
  | 0, position, result => if position = 0 then none else some (position, result)
  | count + 1, position, result => do
    if position = 0 then none else
      let v ← read position
      if v.after = 0 then none else
        scan text read count (aggregateNext text v.after count) (result.put v.cell v.queriesValidity)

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
    (encode : β → Integer.Interval) (queries : Component α → Bool) (n position : Nat) (pool : Pool) :
    scan text (supplied g check encode queries) n position pool =
      (readAggregateValues g check n position).map (fun out =>
        (out.after, (out.rows.map (fun r => (encode r.2, queries r.1))).foldl (fun p v => p.put v.1 v.2) pool)) := by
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
    (encode : β → Integer.Interval) (queries : Component α → Bool) (n position : Nat) (pool : Pool) :
    scan text (supplied g check encode queries) n position pool =
      (readAggregateValues g check n position).map (fun out =>
        (out.after, pool.segment (out.rows.map (fun r => encode r.2)) (out.rows.any (fun r => queries r.1)))) := by
  rw [scan_source]
  cases readAggregateValues g check n position with
  | none => rfl
  | some out => simp only [Option.map_some, Pool.writes, List.map_map, List.any_map, Function.comp_def]

end Silver.ScalarFunctions.Initializers.NativeArrayValues
