module

public import Silver.ScalarExpressionFunctionPackageNative
public import Silver.ApplicationPackageDeclarationsMetadataTypes

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations

/-- Both arms write the same footer fields and retain the original global
frame at the returned cursor. The old row supplies all other native types. -/
theorem ArmResult.installed_domain {text : Source} (arm : ArmResult) (h : PackageHeader) (globals : ParserState)
    (valid : ValidText text) (framed : ReaderFrame text globals) (typed : h.signature.info.Typed)
    (item : h.item.Typed) (index : h.index ≤ maxRoutines) (cursor : arm.following ≤ text.length + 1)
    (reads : arm.reads.length = maxStates) (writes : arm.writes.length = maxStates)
    (callees : arm.directCallees.length = maxRoutines) :
    let out := arm.install h globals
    ReaderFrame text out.globals ∧ out.info.Typed := by
  let row := arm.routine h
  obtain ⟨sn, bn, sr, br, sf, sa, bf, _, ff, n, domain, identity, _, _⟩ := item
  have rowTyped : row.Typed :=
    ⟨sn, bn, sr, br, sf, sa, bf, Nat.le_trans cursor (Nat.add_le_add_right valid.2 1), ff, n, domain, identity, reads, writes, callees⟩
  obtain ⟨name, bodyName, units, exports, states, routines, _, parameters, es, ss, rs, ps, protectedFields⟩ :=
    MetadataTypes.set_routine typed (h.index - 1) row rowTyped
  exact ⟨framed.at_position cursor, ⟨name, bodyName, units, exports, states, routines, index, parameters, es, ss, rs, ps, protectedFields⟩⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
