module

public import Silver.ApplicationStaticBooleanReaderImports

@[expose] public section

namespace Silver.ApplicationPackageOriginal.Actual.ModelLibraries
open Compose BooleanElaboration BooleanElaboration.Native
open BooleanElaboration.Native.SourceImports

/-- Replay a closed reader's model trace with the actual leaf imports. Each
recursive relation call has a bounded result, including the zero return. -/
private theorem original_tail {imports : Imports} (meaning : Meaning imports)
    {text : Source} (valid : Compose.Expressions.ValidText text) {frame : ParserState} {relation : Reader}
    (bounded : BoundedReader relation text frame) {selected input output}
    (run : TailExec modelImports relation text frame selected input output)
    (within : input.after ≤ text.length + 1) : TailExec imports relation text frame selected input output := by
  induction run with
  | finished step =>
    exact .finished ((meaning.tail_step valid _ _ _ _ within).trans step)
  | @next input middle output step _ ih =>
    obtain ⟨operator, _, _, _, update⟩ := tail_next_source step
    have middleBound : middle.after ≤ text.length + 1 := by
      rw [update]
      exact (bounded _ (Predicate.chainAfter_bound text _ operator within)).limit
    exact .next ((meaning.tail_step valid _ _ _ _ within).trans step) (ih middleBound)

private theorem original_condition {imports : Imports} (meaning : Meaning imports)
    {text : Source} {frame : ParserState} {position : Nat} (domain : SourceChecks.Domain text frame position)
    (relation : Reader) (bounded : BoundedReader relation text frame) {output : Result}
    (run : ConditionExec modelImports relation text frame position output) :
    ConditionExec imports relation text frame position output := by
  unfold ConditionExec at run ⊢
  dsimp only at run ⊢
  have within := (bounded position domain.cursor).limit
  split at run
  · rename_i failed
    simpa only [failed, ↓reduceIte] using run
  · rename_i present
    simp only [present, ↓reduceIte]
    rw [meaning.chain text domain.textValid _ within]
    exact original_tail meaning domain.textValid bounded run within

/-- Evaluate the four static Boolean bodies with the native imports supplied
by the given object library and the same closed recursive family in every call. -/
def closedBooleans (objects : ApplicationPackageDeclarations.ObjectLibraries) : Library objects where
  readers := closedReader
  contracts stage text frame position domain := by
    by_cases failed : (closedReader stage text frame position).after = 0
    · exact Or.inl failed
    · exact Or.inr (closedReader_bounds text frame stage position domain.cursor failed)
  bodies := by
    let meaning := ofObjects_meaning objects
    constructor
    · intro text frame position domain
      exact (closed_stage_equation text frame .primary position domain.cursor).trans
        ((meaning.primary domain (closedReader .condition) (closedReader_bounds text frame .condition)).symm.trans
          (primary_body_denotation _ ⟨closedReader .condition, closedReader .primary⟩ text frame position).symm)
    · intro text frame position domain
      exact (closed_stage_equation text frame .factor position domain.cursor).trans
        ((meaning.factor domain (closedReader .primary)).symm.trans
          (factor_body_denotation _ ⟨closedReader .condition, closedReader .primary⟩ text frame position).symm)
    · intro initial domain
      exact (closed_stage_equation initial.text initial.state .relation initial.position domain.cursor).trans
        ((meaning.relation domain (closedReader .factor) (closedReader_bounds initial.text initial.state .factor)).symm.trans
          (Relation.denotation _ (closedReader .factor) initial).symm)
    · intro initial domain
      apply (Condition.body_denotation _ _ initial _).mpr
      apply original_condition meaning domain (closedReader .relation) (closedReader_bounds initial.text initial.state .relation)
      rw [closed_stage_equation initial.text initial.state .condition initial.position domain.cursor]
      exact runCondition_execution _ _ _ _ domain.cursor
        (fun start within => (closedReader_bounds initial.text initial.state .relation start within).limit)

end Silver.ApplicationPackageOriginal.Actual.ModelLibraries
