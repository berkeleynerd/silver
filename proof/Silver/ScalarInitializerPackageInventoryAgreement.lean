module

public import Silver.ScalarInitializerApplicationExecution
public import Silver.ScalarExpressionFunctionPackageRowAgreement

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Packages Occurrence ExpressionFunctions ExpressionFunctions.PackageNative
open ApplicationAdmission ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageInitializers

private theorem sameSpecification {reader text seed first rows last first' rows' last'}
    (start : specificationStart (modelSpecificationCalls reader) text seed = .loop first)
    (otherStart : specificationStart (modelSpecificationCalls reader) text seed = .loop first')
    (one : SpecificationInventories reader text first rows (.ready last))
    (two : SpecificationInventories reader text first' rows' (.ready last')) :
    first = first' ∧ rows = rows' ∧ last = last' := by
  cases SpecificationStart.loop.inj (start.symm.trans otherStart)
  obtain ⟨same, finish⟩ := one.unique two
  exact ⟨rfl, same, SpecificationExit.ready.inj finish⟩

/-- Both public elaboration and the constructed library use the very same
specification rows, hence the same ordered initializer seed list. -/
theorem Initialization.routine_specification {imports reader sources represented ambient answer}
    {program : Program imports reader sources represented ambient answer} (initialized : Initialization program) :
    initialized.first = program.routineSource.specStart ∧ initialized.specRows = program.routineSource.specRows ∧
      initialized.last = program.routineSource.specEnd :=
  sameSpecification initialized.specStart program.routineSource.started initialized.specSource program.routineSource.specified

private theorem stateRows_equal {text : Source} {left right : List (StateObject × ObjectSyntax)}
    (order : left.map Prod.fst = right.map Prod.fst)
    (one : ∀ row ∈ left, row.2.SourceAt text row.1.before.globals row.1.before.info false row.1.object)
    (two : ∀ row ∈ right, row.2.SourceAt text row.1.before.globals row.1.before.info false row.1.object) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> first | rfl | cases order
  | cons head rest ih =>
    cases right with
    | nil => cases order
    | cons head' rest' =>
      obtain ⟨row, syntax₁⟩ := head
      obtain ⟨row', syntax₂⟩ := head'
      obtain ⟨same, tail⟩ := List.cons.inj order
      change row = row' at same
      cases same
      cases (one (row, syntax₁) List.mem_cons_self).unique (two (row, syntax₂) List.mem_cons_self)
      have remaining := ih tail (fun item member => one item (List.mem_cons_of_mem _ member))
        (fun item member => two item (List.mem_cons_of_mem _ member))
      exact congrArg (List.cons _) remaining

/-- Ordered public and private initialization generates a single inventory
for a fixed package history, independently of the runtime argument list. -/
theorem Initialization.unique {imports reader sources represented ambient answer}
    {program : Program imports reader sources represented ambient answer} (one two : Initialization program) : one = two := by
  rcases one with ⟨first, last, rows, start, spec, _, states, order, stateSource, _, _⟩
  rcases two with ⟨first', last', rows', start', spec', _, states', order', stateSource', _, _⟩
  obtain ⟨rfl, rfl, rfl⟩ := sameSpecification start start' spec spec'
  cases stateRows_equal (order.trans order'.symm) stateSource stateSource'
  rfl

/-- Once the package body statements agree at the same physical scan, its
source inventory, callable environment and private completion history agree. -/
theorem Program.unique_of_bodies {imports reader sources represented ambient answer}
    (bodies : BodyAgreement (.packed sources .packageBody))
    (one two : Program imports reader sources represented ambient answer) : one = two := by
  rcases one with ⟨spec, result, specified, _, _, _, _, parsed, _, history, p, lib, checks, source, _, _, _⟩
  rcases two with ⟨spec', result', specified', _, _, _, _, parsed', _, history', p', lib', checks', source', _, _, _⟩
  cases specified.symm.trans specified'
  cases parsed.symm.trans parsed'
  cases history.unique history'
  obtain ⟨rfl, rfl, rfl⟩ := source.agree_of_bodies bodies source'
  rcases source with ⟨a, b, rows, began, read, chain⟩
  rcases source' with ⟨a', b', rows', began', read', chain'⟩
  obtain ⟨rfl, rfl, rfl⟩ := sameSpecification began began' read read'
  rfl

theorem Program.unique {imports reader sources represented ambient answer}
    (one two : Program imports reader sources represented ambient answer) : one = two :=
  one.unique_of_bodies (body_agreement _) two

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
