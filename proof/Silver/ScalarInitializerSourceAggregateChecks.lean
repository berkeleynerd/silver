module

public import Silver.ScalarInitializerSourceComponents
public import Silver.ScalarInitializerOccurrenceTables

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

def integerComponentCheck (caller : Caller) (bodies : Bodies) (flow : Predicate.Flow) (domain : Interval)
    (c : Component IntegerOperand) : Option Interval :=
  captureInteger (checkAt (expressionActualOps caller) c.parsed.value.entries bodies) flow domain c.term

def booleanComponentCheck (caller : Caller) (bodies : Bodies) (flow : Predicate.Flow)
    (c : Component BooleanOperand) : Option Unit :=
  (c.term.analyze caller (checkAt (expressionActualOps caller) c.parsed.value.entries bodies) flow).map fun _ => ()

private theorem component_originals {file : OriginalFile} {g : Mixed.Grammar file.prefixBytes α} {caller embed}
    {check : Component α → Option β} {n p out} (source : AggregateValuesAt g check n p out)
    (first : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (original : g.Original caller embed) :
    ∀ c ∈ out.rows.map Prod.fst, Mixed.Facts file caller embed c.start c.parsed := by
  intro c member
  obtain ⟨row, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, final, members, _⟩ := source.extent bound
  obtain ⟨start, progress, finish, parsed, _⟩ := members row listed
  exact original (Nat.le_trans first start) (Nat.le_trans (Nat.le_of_lt progress) (Nat.le_trans finish final)) parsed

private theorem check_rows (term : α → γ) (check : γ → Option β) (rows : List (α × β))
    (checked : ∀ row ∈ rows, check (term row.1) = some row.2) :
    (rows.map (fun row => term row.1)).mapM check = some (rows.map Prod.snd) := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    have first := checked head List.mem_cons_self
    have later := ih fun row listed => checked row (List.mem_cons_of_mem head listed)
    simp only [List.map_cons, List.mapM_cons, first, later, bind, Option.bind_some, pure]

/-- Every interval stored in the physical array is the one inferred for that
component with the same pre-aggregate flow and the original occurrence table. -/
theorem AggregateValuesAt.integer_checks {file : OriginalFile} {g : Mixed.Grammar file.prefixBytes IntegerOperand}
    {caller bodies flow domain n p out} (source : AggregateValuesAt g (integerComponentCheck caller bodies flow domain) n p out)
    (first : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (original : g.Original caller ExpressionActual.integer) :
    let cs := out.rows.map Prod.fst
    (cs.map Component.term).mapM (captureInteger (checkAt (expressionActualOps caller) (componentEntries cs) bodies)
      flow domain) = some (out.rows.map Prod.snd) := by
  let cs := out.rows.map Prod.fst
  let joined := checkAt (expressionActualOps caller) (componentEntries cs) bodies
  have sourceFacts := component_originals source first bound original
  obtain ⟨_, _, members, ordered⟩ := source.extent bound
  have all (row : Component IntegerOperand × Interval) (listed : row ∈ out.rows) :
      captureInteger joined flow domain row.1.term = some row.2 := by
    have checked := (members row listed).2.2.2.2
    have member : row.1 ∈ cs := List.mem_map.mpr ⟨row, listed, rfl⟩
    have merged := (integer_component_results sourceFacts ordered member bodies bodies flow (scalarState emptyFrame)).1
    change captureInteger _ flow domain row.1.term = some row.2 at checked
    unfold captureInteger at checked ⊢
    rw [merged] at checked
    exact checked
  simpa only [cs, List.map_map, Function.comp_def] using
    (check_rows Component.term (captureInteger joined flow domain) out.rows all)

theorem AggregateValuesAt.boolean_checks {file : OriginalFile} {g : Mixed.Grammar file.prefixBytes BooleanOperand}
    {caller bodies flow n p out} (source : AggregateValuesAt g (booleanComponentCheck caller bodies flow) n p out)
    (first : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (original : g.Original caller ExpressionActual.boolean) :
    let cs := out.rows.map Prod.fst
    (cs.map Component.term).all (fun t => (t.analyze caller
      (checkAt (expressionActualOps caller) (componentEntries cs) bodies) flow).isSome) = true := by
  let cs := out.rows.map Prod.fst
  have sourceFacts := component_originals source first bound original
  obtain ⟨_, _, members, ordered⟩ := source.extent bound
  apply List.all_eq_true.mpr
  intro term listed
  obtain ⟨c, member, rfl⟩ := List.mem_map.mp listed
  obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp member
  have cm : row.1 ∈ cs := List.mem_map.mpr ⟨row, inRows, rfl⟩
  have merged := (boolean_component_results sourceFacts ordered cm bodies bodies flow (scalarState emptyFrame)).1
  have checked := (members row inRows).2.2.2.2
  unfold booleanComponentCheck at checked
  rw [merged] at checked
  obtain ⟨value, found, _⟩ := Option.map_eq_some_iff.mp checked
  simp only [found, Option.isSome_some]

end Silver.ScalarFunctions.Initializers
