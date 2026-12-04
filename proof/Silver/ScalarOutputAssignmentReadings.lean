module

public import Silver.ScalarOutputAssignmentBodies
public import Silver.ScalarCallAssignmentExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Assignments.Native
open Predicate PackageBindings ScalarReadEffects ScalarExpression.Native ApplicationPackages

/-- Integer and Boolean assignment readers both default to the empty mask,
all array elements and no watched object. The condition result retains both
physical flows even though assigning the flag uses only its cursor and reads. -/
noncomputable def originalReaders (file : OriginalFile) (model : ParseContext → ActiveFlow → Flow)
    (bodies : Visibility.Catalog → Bodies) (lengths : ParseContext → ConditionGrammar file.prefixBytes) :
    Readers file.prefixBytes where
  integer ctx p facts catalog :=
    let r := reachedSource file ctx catalog ⟨0, 0⟩ (model ctx) (bodies catalog) (lengths ctx)
    integerResult ⟨ctx, catalog, none⟩ (bodies catalog) (model ctx facts) ((r.integer .allElements facts).read p)
  boolean ctx p facts catalog :=
    let r := reachedSource file ctx catalog ⟨0, 0⟩ (model ctx) (bodies catalog) (lengths ctx)
    match (r.condition .allElements).read facts p with
    | none => (invalidCondition facts, noReads)
    | some v => (v.result, ReadEffects.complete ⟨ctx, catalog, none⟩ (.boolean v.original.value.term) v.original.value.entries)

def Body.execute {text : Source} (body : Body) (readers : Readers text) (ctx : ParseContext)
    (catalog : Visibility.Catalog) (input : ApplicationScan) : ApplicationScan :=
  body.apply text ctx catalog input (body.kind.value readers ctx catalog input.scan)

theorem original_value {file : OriginalFile} {ctx catalog model bodies lengths} {input : BodyScan} {rhs : Rhs}
    (bounded : scalarAssignmentStart file.prefixBytes input ≤ file.prefixBytes.length + 1)
    (source : At file ctx (reachedSource file ctx catalog ⟨0, 0⟩ (model ctx) (bodies catalog) (lengths ctx))
      (model ctx) (bodies catalog) input rhs) :
    (RhsSourceKind rhs).value (originalReaders file model bodies lengths) ctx catalog input = sourceValue ctx catalog rhs := by
  let r := reachedSource file ctx catalog ⟨0, 0⟩ (model ctx) (bodies catalog) (lengths ctx)
  cases source with
  | @integer p b target original checked =>
    have read := ((r.integer .allElements input.facts).recognizes bounded).mpr original
    have positive := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (((r.integer .allElements input.facts).bounds bounded original).1))
    have counted := (reachedSource_unfold (file := file) (ctx := ctx) (catalog := catalog) (mask := ⟨0, 0⟩)
      (model := model ctx) (bodies := bodies catalog) (lengths := lengths ctx)).1.integer .allElements input.facts
      (Nat.zero_le _) bounded original
    have limit : p.value.term.readCount ≤ ScalarExpression.maxOperands := counted.2
    let effects : ReadEffects.Context := ⟨ctx, catalog, none⟩
    have result := (congrArg (integerResult effects (bodies catalog) (model ctx input.facts)) read).trans
      (integerResult_read effects (bodies catalog) (model ctx input.facts) p b positive limit checked)
    exact congrArg (fun v : FullResult => (⟨v.after, v.bounds, v.reads⟩ : Value)) result
  | @boolean p noScalar noArray target original =>
    have read := ((r.condition .allElements).recognizes bounded).mpr original
    simp only [RhsSourceKind, Kind.value, originalReaders, show (reachedSource file ctx catalog ⟨0, 0⟩
      (model ctx) (bodies catalog) (lengths ctx)) = r from rfl, read]
    rfl

/-- The native executable body takes its single RHS value from the same source
reading that supplies the runtime store proof and the assignment schemas. -/
theorem original_assignment {file : OriginalFile} {ctx catalog model bodies lengths} {input : ApplicationScan} {rhs : Rhs}
    (bounded : scalarAssignmentStart file.prefixBytes input.scan ≤ file.prefixBytes.length + 1)
    (source : At file ctx (reachedSource file ctx catalog ⟨0, 0⟩ (model ctx) (bodies catalog) (lengths ctx))
      (model ctx) (bodies catalog) input.scan rhs) :
    (implementation (RhsSourceKind rhs)).execute (originalReaders file model bodies lengths) ctx catalog input =
      rhs.finish file.prefixBytes ctx catalog input := by
  have kind : (implementation (RhsSourceKind rhs)).kind = RhsSourceKind rhs := by cases rhs <;> rfl
  rw [Body.execute, kind, original_value bounded source]
  exact assignment_denotation ..

end Silver.ScalarFunctions.Occurrence.Mixed.Assignments.Native
