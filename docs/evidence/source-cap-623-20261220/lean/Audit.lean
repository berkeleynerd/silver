import Lean
import Silver.FiniteWitness

open Lean

/- Follow references in the checked environment. Include generated Silver
declarations and definitions from the imported modules. A positive control
checks that the unrelated capped sibling entry points remain observable. -/
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let siblings := [``Silver.Output.Member, ``Silver.Named.Member, ``Silver.Arguments.Member]
  let roots := [``Silver.Member, ``Silver.accepts, ``Silver.Cursor.isMember,
    ``Silver.Semantics.admitted_assurance, ``Silver.ApplicationUnits.Fits,
    ``Silver.ApplicationUnits.pack, ``Silver.ApplicationUnits.pack_valid,
    ``Silver.ApplicationUnits.Bundle.complete_budget, ``Silver.Guarded.Member,
    ``Silver.Guarded.accepts, ``Silver.Guarded.SourceMeaning, ``Silver.Guarded.rangeObligations,
    ``Silver.Guarded.selected_range_bounds, ``Silver.Guarded.missing_uses_default,
    ``Silver.FiniteWitness.unbounded, ``Silver.FiniteWitness.guard_iff,
    ``Silver.FiniteWitness.guarded_discharge, ``Silver.Source.reconstructed_source_lex]
  for root in siblings ++ roots do
    let mut seen : NameSet := {}
    let mut queue := [root]
    repeat
      let current :: remaining := queue | break
      queue := remaining
      if seen.contains current then continue
      seen := seen.insert current
      let some decl := env.find? current | throwError "absent declaration {current}"
      for dep in decl.getUsedConstantsAsSet do
        if let some idx := env.getModuleIdxFor? dep then
          if (`Silver).isPrefixOf env.header.moduleNames[idx]! then
            queue := dep :: queue
    let capped := seen.contains ``Silver.maxSourceLength
    let values := seen.contains ``Silver.valueLimit
    if capped != siblings.contains root then throwError "unexpected source dependency for {root}"
    logInfo m!"{root} {seen.toList.length} Silver constants, maxSourceLength={capped}, valueLimit={values}"
