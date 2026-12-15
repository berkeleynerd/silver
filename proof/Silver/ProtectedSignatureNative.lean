module

public import Silver.ProtectedSignatureCallbacks

@[expose] public section

namespace Silver.ApplicationPackageDeclarations.SignatureNative.Current
open Compose ApplicationNative Control ApplicationPackageProcedure

set_option backward.dsimp.instances true
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem declarations_member (calls : Calls) (fresh : Fresh) (member : Bool) (prior : Locals)
    (source : Source) (outer : ParserState) (info : PackageBindings.Metadata) (completing : Bool) :
    (SignatureNative.body.declarations.foldl (Declaration.eval (functions calls fresh))
      (inputLocals prior source outer info completing member)) .truth "protected_member" = member := by
  rfl

attribute [local irreducible] entry SignatureNative.entry iteration finish

/-- The complete current body differs from the reference only at its explicit
scope argument. Both loops and every early return observe the same full store. -/
theorem body_equal (calls : Calls) (fresh : Fresh) (procedures : ProcedureCalls) (backing : Backing)
    (prior : Locals) (source : Source) (outer : ParserState) (info : PackageBindings.Metadata)
    (completing member : Bool) (result : Locals → Prop) :
    body.Exec (functions calls fresh) procedures backing (inputLocals prior source outer info completing member) result =
      SignatureNative.body.Exec (selected calls fresh member).get procedures backing
        (inputLocals prior source outer info completing member) result := by
  have steps : iteration.step (functions calls fresh) procedures backing =
      iteration.step (selected calls fresh member).get procedures backing := by
    funext store
    exact iteration_equal calls fresh member procedures backing store _ _ _
  simp only [Body.Exec, body,
    show SignatureNative.body.entry = SignatureNative.entry from rfl,
    show SignatureNative.body.iteration = iteration from rfl,
    show SignatureNative.body.finish = finish from rfl,
    show SignatureNative.body.guarded = some (present opened.expression, .assign position opened.expression) from rfl]
  rw [entry_equal, declarations_member, declarations_equal calls fresh member]
  simp only [finish_equal calls fresh member, steps]
  rfl

theorem exec_iff (calls : Calls) (fresh : Fresh) (procedures : ProcedureCalls) (backing : Backing)
    (prior : Locals) (source : Source) (outer : ParserState) (info : PackageBindings.Metadata)
    (completing member : Bool) (result : SignatureResult) :
    body.Exec (functions calls fresh) procedures backing (inputLocals prior source outer info completing member)
      (fun store => result = projectResult store) ↔
      SignatureExec (rawCalls (selected calls fresh member) procedures) source outer info completing result := by
  rw [body_equal]
  have initial : inputLocals prior source outer info completing member =
      SignatureNative.inputLocals (prior.set .truth "protected_member" member) source outer info completing := by
    unfold inputLocals SignatureNative.inputLocals
    rw [Locals.set_commute_names _ .truth .truth "completing" "protected_member" _ _ (by decide),
      Locals.set_commute_names _ .metadata .truth "info" "protected_member" _ _ (by decide),
      Locals.set_commute_names _ .state .truth "outer" "protected_member" _ _ (by decide),
      Locals.set_commute_names _ .source .truth "text" "protected_member" _ _ (by decide)]
  rw [initial]
  exact SignatureNative.exec_iff _ procedures backing _ source outer info completing result

end Silver.ApplicationPackageDeclarations.SignatureNative.Current
