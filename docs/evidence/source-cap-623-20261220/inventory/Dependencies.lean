import Lean

/- Extract imported constants, including generated and private declarations.
   Direct type references are kept apart from value/proof references. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Silver.Audit}] {}
  let env := env.setExporting false
  let some path ← IO.getEnv "INVENTORY_TSV" | throw <| IO.userError "Set INVENTORY_TSV"
  let out ← IO.FS.Handle.mk path .write
  let origin := fun (n : Name) => do
    let i ← env.getModuleIdxFor? n
    let m := env.header.moduleNames[i]!
    guard ((`Silver).isPrefixOf m)
    return m
  let names := fun (xs : Array Name) =>
    String.intercalate " " ((xs.filter fun n => (origin n).isSome).toList.map toString)
  let offset := ((← IO.getEnv "INVENTORY_SKIP").getD "0").toNat?.getD 0
  let mut seen := 0
  for (n, c) in env.constants.toList do
    if let some m := origin n then
      seen := seen + 1
      if seen ≤ offset then continue
      let deps := c.type.getUsedConstants
      let other := match c.value? (allowOpaque := true) with
        | some v => v.getUsedConstants
        | none => c.getUsedConstantsAsSet.toList.toArray.filter (!deps.contains ·)
      let kind := match c with
        | .thmInfo _ => "thm"
        | .defnInfo _ => "def"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec"
        | .inductInfo _ => "inductive"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
        | .axiomInfo _ => "axiom"
      out.putStrLn s!"{m}\t{n}\t{kind}\t{names deps}\t{names other}"
  out.flush
