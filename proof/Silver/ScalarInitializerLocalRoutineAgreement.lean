module

public import Silver.ScalarInitializerMainWalk

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Compose Predicate Initializers ExpressionFunctions

/-- At each written output assignment the exact RHS reader supplies one
operand. Skipping a non-output formal leaves the source frame unchanged. -/
theorem OutputPrefix.SourceAt.agree {file readFrame count catalog bodies lengths formals frame rows final other out}
    (one : OutputPrefix.SourceAt file readFrame count catalog bodies lengths formals frame rows final)
    (two : OutputPrefix.SourceAt file readFrame count catalog bodies lengths formals frame other out) :
    rows = other ∧ final = out := by
  refine ⟨?_, one.complete.symm.trans two.complete⟩
  induction one generalizing other out with
  | done => cases two; rfl
  | skip present absent rest ih =>
    cases two with
    | skip _ _ source => exact ih source
    | output _ written _ _ => contradiction
  | output present written step rest ih =>
    cases two with
    | skip _ absent _ => contradiction
    | output _ _ next tail =>
      cases Option.some.inj (step.read.symm.trans next.read)
      cases step.complete.symm.trans next.complete
      rw [ih tail]

namespace Ordinary

/-- Both original readings start the same local routine at the same body
entry, after its original declarations, formal installation, and any output
assignments. The anchored statement reader must identify that block. -/
structure LocalBodyAgreement (file : OriginalFile) : Prop where
  function : ∀ {locals bound mark left right outer arguments prior lengths after out},
    LocalAt ⟨file, locals, bound, mark, left⟩ outer arguments prior
      (functionHeaderFrame file.prefixBytes outer arguments) lengths after →
    LocalAt ⟨file, locals, bound, mark, right⟩ outer arguments prior
      (functionHeaderFrame file.prefixBytes outer arguments) lengths out →
    left.statements = right.statements
  procedure : ∀ {locals bound ready outputs left right outer arguments prior earlier lengths after out},
    ProcedureAt ⟨file, locals, bound, ready, outputs, left⟩ outer arguments prior earlier
      (procedureHeaderFrame file.prefixBytes outer arguments) lengths after →
    ProcedureAt ⟨file, locals, bound, ready, outputs, right⟩ outer arguments prior earlier
      (procedureHeaderFrame file.prefixBytes outer arguments) lengths out →
    left = right

/-- Both ordinary routine wrappers retain their own native dispatcher,
post-formal starting state, stop, and required-statement selector. -/
theorem localBodyAgreement (file : OriginalFile) : LocalBodyAgreement file where
  function := fun one two => ClosedPhysical.SourceTrace.unique one.anchored two.anchored
  procedure := fun one two => ClosedPhysical.SourceTrace.unique one.anchored two.anchored

/-- The physical local declaration, binding and return read agree once the
anchored statement body has been identified. The projected native return
fields alone would lose its expression tree. -/
theorem LocalAt.agree_of_bodies {file : OriginalFile} (bodies : LocalBodyAgreement file)
    {one two : LocalFunction} {outer arguments prior leftLengths rightLengths after out calls}
    (firstFile : one.file = file) (secondFile : two.file = file)
    (first : LocalAt one outer arguments prior (functionHeaderFrame one.file.prefixBytes outer arguments) leftLengths after)
    (second : LocalAt two outer arguments prior (functionHeaderFrame two.file.prefixBytes outer arguments) rightLengths out)
    (read : FunctionObservations one calls outer arguments after) (other : FunctionObservations two calls outer arguments out) :
    one = two := by
  rcases one with ⟨f, locals, bound, mark, ⟨block, ret⟩⟩
  rcases two with ⟨g, locals', bound', mark', ⟨block', ret'⟩⟩
  cases firstFile
  cases secondFile
  have rows := Option.some.inj (first.declarations.symm.trans second.declarations)
  cases rows
  cases read.bound.symm.trans other.bound
  cases first.resultRead.trans second.resultRead.symm
  cases first.canonicalLengths.trans second.canonicalLengths.symm
  cases bodies.function first second
  have returned := first.body.returned
  rw [read.body.symm.trans other.body] at returned
  cases Option.some.inj (returned.symm.trans second.body.returned)
  rfl

/-- The formal walk fixes the installed input frame. Each original output
step then fixes its complete operand, intermediate frame and final body
entry. The only remaining syntax is the anchored statement block. -/
theorem ProcedureAt.agree_of_bodies {file : OriginalFile} (bodies : LocalBodyAgreement file)
    {one two : LocalProcedure} {outer arguments prior earlier leftLengths rightLengths after out}
    (firstFile : one.file = file) (secondFile : two.file = file)
    (first : ProcedureAt one outer arguments prior earlier
      (procedureHeaderFrame one.file.prefixBytes outer arguments) leftLengths after)
    (second : ProcedureAt two outer arguments prior earlier
      (procedureHeaderFrame two.file.prefixBytes outer arguments) rightLengths out) : one = two := by
  rcases one with ⟨f, locals, bound, ready, outputs, block⟩
  rcases two with ⟨g, locals', bound', ready', outputs', block'⟩
  cases firstFile
  cases secondFile
  cases Option.some.inj (first.declarations.symm.trans second.declarations)
  cases first.parameters.complete.symm.trans second.parameters.complete
  cases first.canonicalLengths.trans second.canonicalLengths.symm
  obtain ⟨rows, endFrame⟩ := first.outputs.agree second.outputs
  cases rows
  cases endFrame
  cases bodies.procedure first second
  rfl

end Ordinary
end Silver.ScalarFunctions.Occurrence.Mixed
