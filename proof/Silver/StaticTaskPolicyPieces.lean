module

public meta import Lean.Elab.Term
public meta import Lean.Elab.ElabRules
public meta import Silver.ApplicationPolicyBodySource

public section
open Lean Elab Term

/-! Construct untrusted candidates for intervening source regions. As in
CertificateJoinWitness, the kernel checks the join with explicit characters.
The offsets and generated literals cannot replace or weaken that equality. -/

private meta def piece (start stop : Nat) : String :=
  String.ofList ((Silver.Source.applicationPolicyBody.toList.drop start).take (stop - start))

elab "policy_text% " start:num stop:num : term => do
  return mkStrLit (piece start.getNat stop.getNat)

elab "policy_chars% " start:num stop:num : term => do
  let char := Lean.mkConst ``Char
  let cons := mkApp (Lean.mkConst ``List.cons [Level.zero]) char
  let mut result := mkApp (Lean.mkConst ``List.nil [Level.zero]) char
  for c in (piece start.getNat stop.getNat).toList.reverse do
    result := mkApp2 cons (toExpr c) result
  return result
