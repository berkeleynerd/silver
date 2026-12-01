module

public import Silver.ScalarInitializerMainChoices

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeArrayValues
open Occurrence Predicate Compose ArrayBindings.InitializerCells

/-- Control metadata and the current physical interval array are distinct
projections of the same Parser_State. Each component updates one physical
slot and the allocation cursor. -/
structure Pool where
  used : Nat
  cells : Storage

def Pool.put (p : Pool) (v : Integer.Interval) : Pool := ⟨p.used + 1, Integer.put p.cells (p.used + 1) v⟩

def Pool.segment (p : Pool) (values : List Integer.Interval) : Pool := ⟨p.used + values.length, install p.cells p.used values⟩

private theorem Pool.segment_empty (p : Pool) : p.segment [] = p := by
  cases p with
  | mk used cells =>
    have same : install cells used [] = cells := by
      funext slot
      exact install_outside cells used [] (by simp only [List.length_nil, Nat.add_zero]; omega)
    simp only [Pool.segment, List.length_nil, Nat.add_zero, same]

private theorem Pool.segment_snoc (p : Pool) (items : List Integer.Interval) (v : Integer.Interval) :
    (p.segment items).put v = p.segment (items ++ [v]) := by
  unfold Pool.put Pool.segment
  rw [install_append_cell]
  simp only [List.length_append, List.length_singleton]
  congr 1
  rw [show p.used + items.length + 1 = p.used + 1 + items.length by omega]

theorem Pool.writes (p : Pool) (items : List Integer.Interval) :
    items.foldl Pool.put p = p.segment items := by
  have suffix (tail prior : List Integer.Interval) :
      tail.foldl Pool.put (p.segment prior) = p.segment (prior ++ tail) := by
    induction tail generalizing prior with
    | nil => simp only [List.foldl_nil, List.append_nil]
    | cons v rest ih =>
      rw [List.foldl_cons, Pool.segment_snoc, ih]
      simp only [List.append_assoc, List.singleton_append]
  simpa only [Pool.segment_empty, List.nil_append] using suffix items []

structure Value where
  after : Nat
  cell : Integer.Interval

def supplied {text : Source} (g : Mixed.Grammar text α) (check : Component α → Option β) (encode : β → Integer.Interval)
    (position : Nat) : Option Value := do
  let parsed ← g.read position
  let checked ← check ⟨position, parsed⟩
  return ⟨parsed.after, encode checked⟩

/-- Array_Values_Model and Boolean_Array_Values_Model share this outer
recursion. Their operand readers close over Source_State. Only Result_State
changes at Put_Array_Value. Zero is tested before the Parsed = Length case. -/
def scan (text : Source) (read : Nat → Option Value) : Nat → Nat → Pool → Option (Nat × Pool)
  | 0, position, result => if position = 0 then none else some (position, result)
  | count + 1, position, result => do
    if position = 0 then none else
      let v ← read position
      if v.after = 0 then none else
        scan text read count (aggregateNext text v.after count) (result.put v.cell)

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
    (encode : β → Integer.Interval) (n position : Nat) (pool : Pool) :
    scan text (supplied g check encode) n position pool =
      (readAggregateValues g check n position).map (fun out =>
        (out.after, (out.rows.map (fun r => encode r.2)).foldl Pool.put pool)) := by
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
    (encode : β → Integer.Interval) (n position : Nat) (pool : Pool) :
    scan text (supplied g check encode) n position pool =
      (readAggregateValues g check n position).map (fun out =>
        (out.after, pool.segment (out.rows.map (fun r => encode r.2)))) := by
  rw [scan_source]
  cases readAggregateValues g check n position with
  | none => rfl
  | some out => simp only [Option.map_some, Pool.writes]

end Silver.ScalarFunctions.Initializers.NativeArrayValues
