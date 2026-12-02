module

public import Silver.ScalarWorkerStatementCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarExpression.Native ApplicationPackages ArrayWriteNative

abbrev indexPolicy : NativeInput.Policy := {NativeInput.ordinary with mode := ScalarExpression.ArrayReadMode.noElements}

attribute [local irreducible] NativeInput.callsAt reachedSource integerResult

variable {file : OriginalFile} (s : BasicStatement.Site file) (lib : PhysicalLibrary)
    (model : s.sources.model [] s.ctx.model = s.ctx.model.flow)

include model in
/-- Both assignment forms read the subscript without recursing into another
array element. The index and right side each use the original incoming flow. -/
private theorem array_integer {policy : NativeInput.Policy} (calls : (statementFrame s policy).Agreement lib)
    {p} (cursor : Position file p) :
    (array lib.toPhysicalWorkers file.prefixBytes s.ctx).integer s.ctx.model p s.before.scan.facts s.catalog policy [] =
      s.sources.readers.integer s.ctx.model p s.before.scan.facts s.catalog policy [] := by
  unfold Sources.readers
  dsimp only
  rw [model]
  exact (calls.atPosition cursor).1

private theorem index_position (entered : Position file s.before.scan.position) :
    Position file (inputAt file s.ctx.model s.catalog s.before).indexStart :=
  entered.afterName.token "(" false (by decide)

include model in
private theorem original_index (entered : Position file s.before.scan.position) :
    Position file ((inputAt file s.ctx.model s.catalog s.before).indexAt s.sources.readers).after := by
  let r := statementFrame s indexPolicy
  have index := r.integerPosition (index_position s entered)
  change Position file ((NativeInput.callsAt file s.ctx.model s.catalog indexPolicy s.before.scan.facts
    (s.sources.model [] s.ctx.model) (s.sources.bodies s.catalog) (s.sources.lengths [] s.ctx.model)).integer _).after
  rw [model]
  exact index

include model in
theorem integer_array_statement (entered : Position file s.before.scan.position)
    (subscript : (statementFrame s indexPolicy).Agreement lib) (value : (statementFrame s NativeInput.ordinary).Agreement lib) :
    let i := inputAt file s.ctx.model s.catalog s.before
    integerRun i (array lib.toPhysicalWorkers file.prefixBytes s.ctx) = integerRun i s.sources.readers := by
  let i := inputAt file s.ctx.model s.catalog s.before
  let actual := array lib.toPhysicalWorkers file.prefixBytes s.ctx
  have index : i.indexAt actual = i.indexAt s.sources.readers :=
    array_integer s lib model subscript (index_position s entered)
  have rhs : i.valueAt actual (i.indexAt s.sources.readers) = i.valueAt s.sources.readers (i.indexAt s.sources.readers) :=
    array_integer s lib model value (((original_index s model entered).token ")" false (by decide)).token ":=" false (by decide))
  change integerRun i actual = integerRun i s.sources.readers
  rw [integer_equation i actual, integer_equation i s.sources.readers, index, rhs]

include model in
private theorem component_reads (first : file.first ≤ s.before.scan.position)
    (subscript : (statementFrame s indexPolicy).Agreement lib) :
    let i := inputAt file s.ctx.model s.catalog s.before
    booleanTargetComponent i (array lib.toPhysicalWorkers file.prefixBytes s.ctx) = booleanTargetComponent i s.sources.readers := by
  let i := inputAt file s.ctx.model s.catalog s.before
  let actual := array lib.toPhysicalWorkers file.prefixBytes s.ctx
  change (if i.badReference then _ else if i.componentArgs.blocked then NativeInput.invalid else
    if i.componentArgs.invalidIndex (i.componentArgs.subscript actual) then NativeInput.invalid
    else ⟨i.componentArgs.closed (i.componentArgs.subscript actual), (i.componentArgs.subscript actual).reads⟩) =
    (if i.badReference then _ else if i.componentArgs.blocked then NativeInput.invalid else
    if i.componentArgs.invalidIndex (i.componentArgs.subscript s.sources.readers) then NativeInput.invalid
    else ⟨i.componentArgs.closed (i.componentArgs.subscript s.sources.readers), (i.componentArgs.subscript s.sources.readers).reads⟩)
  split
  · rfl
  split
  · rfl
  rename_i allowed
  have advances : i.componentArgs.position < i.componentArgs.opened :=
    Nat.lt_of_not_ge (fun stalled => allowed (Or.inl stalled))
  have cursor : Position file i.componentArgs.opened :=
    Or.inr ⟨Nat.le_trans first (Nat.le_of_lt advances), fixedAfter_result_bound _ _ "(" false (by decide)⟩
  have index : i.componentArgs.subscript actual = i.componentArgs.subscript s.sources.readers :=
    array_integer s lib model subscript cursor
  rw [index]

include model in
/-- The Boolean component helper may return zero before the condition call.
Both executions then use the condition worker's zero-cursor result. -/
theorem boolean_array_statement (first : file.first ≤ s.before.scan.position)
    (bound : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (subscript : (statementFrame s indexPolicy).Agreement lib) (value : (statementFrame s NativeInput.ordinary).Agreement lib) :
    let i := inputAt file s.ctx.model s.catalog s.before
    booleanRun i (array lib.toPhysicalWorkers file.prefixBytes s.ctx) = booleanRun i s.sources.readers := by
  let i := inputAt file s.ctx.model s.catalog s.before
  let actual := array lib.toPhysicalWorkers file.prefixBytes s.ctx
  let component := booleanTargetComponent i s.sources.readers
  have componentEq : booleanTargetComponent i actual = component := component_reads s lib model first subscript
  have cursor : Position file component.after := by
    by_cases failed : component.after = 0
    · exact Or.inl failed
    · have returned := (component_projection (i := i) (r := s.sources.readers) failed).2.2.2
      change Position file (booleanTargetComponent i s.sources.readers).after
      rw [returned]
      exact (original_index s model (Or.inr ⟨first, bound⟩)).token ")" false (by decide)
  have rhs : i.conditionAt actual component = i.conditionAt s.sources.readers component := by
    change _ = (NativeInput.callsAt file s.ctx.model s.catalog NativeInput.ordinary s.before.scan.facts
      (s.sources.model [] s.ctx.model) (s.sources.bodies s.catalog) (s.sources.lengths [] s.ctx.model)).boolean _
    rw [model]
    exact (value.atPosition (cursor.token ":=" false (by decide))).2.1
  change booleanRun i actual = booleanRun i s.sources.readers
  rw [boolean_equation i actual, boolean_equation i s.sources.readers, componentEq]
  change (if booleanRejected i i.target component (i.conditionAt actual component).1 then _ else _) =
    (if booleanRejected i i.target component (i.conditionAt s.sources.readers component).1 then _ else _)
  rw [rhs]

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
