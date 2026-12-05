module

public import Silver.ScalarCallControlEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate Packages ApplicationPackages

theorem Statements.StepAt.silent {file ctx catalog bodies lengths before item after}
    (source : Statements.StepAt file ctx catalog bodies lengths before item after)
    (pure : ctx.pure = true) (closed : ctx.hasArguments = false) (noEffects : ctx.procedureEffects = false) : item.Silent := by
  cases source with
  | null | assignment | arrayAssignment | textAssignment => trivial
  | reject original =>
    have denied : ctx.argumentEffectsAllowed = false := by simp [ParseContext.argumentEffectsAllowed, closed, noEffects]
    exact Bool.noConfusion (denied.symm.trans original.argumentEffectsAllowed)
  | output original _ _ _ =>
    have denied : ctx.outputAllowed = false := by simp [ParseContext.outputAllowed, pure, noEffects]
    exact Bool.noConfusion (denied.symm.trans original.outputAllowed)

/-- A package function disables procedure calls before entering its statement
scanner. A closed local function supplies the empty procedure table instead. -/
theorem ProcedureCall.Original.impossible {file} {s : ProcedureCallNative.Sources file} {site id p out}
    (read : ProcedureCall.Original s site id p out)
    (disabled : site.before.allowProcedureCalls = false ∨ (site.catalog.role = .closedLocal ∧ site.locals.items = [])) : False := by
  cases read with
  | @statement c result trace =>
    rcases disabled with flag | ⟨role, empty⟩
    · exact Bool.noConfusion (flag.symm.trans trace.enabled)
    · have sig := ProcedureCallNative.original_signature trace.header
      have head := (ProcedureCallNative.resolve_post trace.originBound
        ((ProcedureCallNative.resolve_iff trace.originBound).mpr trace.header)).2.2
      cases id : c.id with
      | localProcedure i =>
        rw [id] at sig
        have active := sig.2.1
        rw [empty] at active
        exact (Nat.not_lt_of_ge active) sig.1
      | libraryProcedure i => simp [ProcedureCallNative.validHead, id, role] at head

namespace ControlBlocks

/-- Both native loop bodies copy the complete outer context and append just
the bound scalar. Record the actual replacement rather than imposing flags
on an independently supplied inner context. -/
def Block.LoopScopes (ctx : ParseContext) : Block → Prop
  | .empty => True
  | .basic _ rest | .procedure _ rest => rest.LoopScopes ctx
  | .conditional _ yes no rest => yes.LoopScopes ctx ∧ no.LoopScopes ctx ∧ rest.LoopScopes ctx
  | .iteration inner _ _ body rest =>
    (∃ row : ScalarExpression.Binding, inner = {ctx with scalarNames := ctx.scalarNames ++ [row]}) ∧
      body.LoopScopes inner ∧ rest.LoopScopes ctx

theorem Composition.silent {file ctx catalog bodies layout lengths before code after}
    (source : Composition file ctx catalog bodies layout lengths before code after)
    (pure : ctx.pure = true) (closed : ctx.hasArguments = false) (noEffects : ctx.procedureEffects = false) (scopes : code.LoopScopes ctx) : code.Silent := by
  induction source with
  | empty => trivial
  | basic head tail ih => exact ⟨head.silent pure closed noEffects, ih pure closed noEffects scopes⟩
  | procedure head tail ih => exact ih pure closed noEffects scopes
  | conditional _ _ _ _ _ _ _ _ ihYes ihNo ihTail =>
    exact ⟨ihYes pure closed noEffects scopes.1, ihNo pure closed noEffects scopes.2.1, ihTail pure closed noEffects scopes.2.2⟩
  | iteration _ _ _ _ _ _ _ _ _ _ ihBody ihTail =>
    obtain ⟨row, copied⟩ := scopes.1
    exact ⟨ihBody (by simpa only [copied] using pure) (by simpa only [copied] using closed)
        (by simpa only [copied] using noEffects) scopes.2.1,
      ihTail pure closed noEffects scopes.2.2⟩

/-- Splice the native tail after the selected statement. The other arms and
loop body keep their original contexts, source scans, and scope boundaries. -/
def Block.append (first rest : Block) : Block :=
  match first with
  | .empty => rest
  | .basic head tail => .basic head (tail.append rest)
  | .procedure call tail => .procedure call (tail.append rest)
  | .conditional arm yes no tail => .conditional arm yes no (tail.append rest)
  | .iteration inner index header body tail => .iteration inner index header body (tail.append rest)

theorem Composition.append {file ctx catalog bodies layout lengths before first middle rest after}
    (head : Composition file ctx catalog bodies layout lengths before first middle)
    (tail : Composition file ctx catalog bodies layout lengths middle rest after) :
    Composition file ctx catalog bodies layout lengths before (first.append rest) after := by
  induction head with
  | empty => exact tail
  | basic step _ ih => exact .basic step (ih tail)
  | procedure step _ ih => exact .procedure step (ih tail)
  | conditional g e y n f j effects _ _ _ ih => exact .conditional g e y n f j effects (ih tail)
  | iteration o h a n r e b x effects _ _ ih => exact .iteration o h a n r e b x effects (ih tail)

theorem Block.LoopScopes.append {ctx : ParseContext} {first rest : Block}
    (a : first.LoopScopes ctx) (b : rest.LoopScopes ctx) : (first.append rest).LoopScopes ctx := by
  induction first with
  | empty => exact b
  | basic _ _ ih | procedure _ _ ih => exact ih a
  | conditional _ _ _ _ _ _ ih => exact ⟨a.1, a.2.1, ih a.2.2⟩
  | iteration _ _ _ _ _ _ ih => exact ⟨a.1, a.2.1, ih a.2.2⟩

theorem Block.NoProcedures.append {first rest : Block}
    (a : first.NoProcedures) (b : rest.NoProcedures) : (first.append rest).NoProcedures := by
  induction first with
  | empty => exact b
  | basic _ _ ih => exact ih a
  | procedure => exact False.elim a
  | conditional _ _ _ _ _ _ ih => exact ⟨a.1, a.2.1, ih a.2.2⟩
  | iteration _ _ _ _ _ _ ih => exact ⟨a.1, ih a.2⟩

end ControlBlocks
end Silver.ScalarFunctions.Occurrence.Mixed
