module

public meta import Lean.Elab.Term
public meta import Lean.Elab.ElabRules

public section
open Lean Elab Term

/-! Compact spelling of long, unchanged source regions. These lists are
untrusted candidates, like CertificateJoinWitness's character lists. The
complete reconstruction is checked against the independent include_str. -/
elab "driver_chars% " s:str : term => do
  let char := Lean.mkConst ``Char
  let cons := mkApp (Lean.mkConst ``List.cons [Level.zero]) char
  let mut result := mkApp (Lean.mkConst ``List.nil [Level.zero]) char
  for c in s.getString.toList.reverse do
    result := mkApp2 cons (toExpr c) result
  return result
