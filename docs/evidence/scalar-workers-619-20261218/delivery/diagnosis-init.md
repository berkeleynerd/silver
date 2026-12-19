# #615 / #619 Initialization_OK diagnosis, 2026-12-19 UTC

I inspected stage d0e74e140001440aec5ffecce25c4f3e2109a448 and the running Linux x86_64 native job 20261219T000217-e784343fd375 on 2d2ec0ce8bcd7f5ab9dea99e9f6e8df7873fe5ad. Both copies of src/silver_library_reports.adb had SHA-256 9dd9ad1cc079e2fc761f2d28bc8f5c2a40777055d4ee0235b03989f3a9181619. Evidence below comes from the native focused session 68de436393e706d3.

## Recommendation

Insert one line at Local_Slot immediately after the return type at line 2169.

```ada
     with Post => (Static => Local_Slot'Result = Checks or else Local_Slot'Result in Local_Witness)
```

All early returns produce Checks, and the remaining returns produce Request_Witness, Candidate_Witness or Checks. The contract covers invalid names, positions and contexts. A real postcondition should prevent contextual inlining and make the call return the same logical function that the policy uses. The range fact alone cannot establish this identity. Keep the implementation, policy, required witnesses and full-domain contracts intact. No new Hide_Info target or audit-policy exception is needed.

## Evidence and mechanism

* At 01:39:55 UTC, 242 of the 280 generated JSON units had Why3 sessions. Only Initialization_OK had a tried, unproved top-level split. Its def'vc.91 timed out with Alt-Ergo, CVC5 and Z3 at the configured 60 seconds and 4000 MiB. The counterexample attempt also timed out. Splits .92 through .105 had no attempts. These are provisional files from an active job.
* The result equality follows the two policy precondition checks in why3shapes. Generated tag GP_Check:1994:VC_POSTCONDITION:silver_library_reports.adb:2305:27 identifies the complete Boolean equality. In the JSON theory array, zero-based module 922 expands Local_Slot into position tests and temporary C572b, with no local_slot call. Module 918 uses a logical local_slot for Initialization_Policy. Module 900 has its guard and dynamic type invariants but no defining equation tying it to the inlined statements. The prover lacks a connection between the two branch selectors. Hiding the recursive Initialization_Index_Model alone would leave that gap.
* Across the 280 silver_library_reports__*.gnat-json files, the only same-unit inlined check tags identify Local_Slot lines 2174, 2179 and 2181 at two call sites. The second site at 6038 in Mixed_Record_Congruence computes the message for Mixed_String_Congruence and risks the same disconnect at the policy equality on 6173. This is a prediction pending native evidence. Record_OK, Record_Policy, Initialization_Policy, Raw_Initialization_Policy and Raw_Record_Policy already use a modular local_slot call. Local_Initialization_Message also has a modular call in both affected generated bodies.

## Verification

Mirror the contract in localCode in proof/Silver/StaticTaskPolicySource.lean. The exact line above including LF adds 100 characters. In shared_exact, adjust both policy_text% and policy_chars% endpoints from 120806 onward by 100, leaving the start 119167 unchanged and ending at 452291. Preserve the literal branch selectors and the exact join. Check Silver.StaticTaskPolicySource on those actual inputs.

Preserve the active job. On the new source, use managed full-helper checks for Local_Slot, Initialization_OK and Mixed_Record_Congruence, then cover all affected policy callers with the focused report unit. Confirm that both subprogram_def bodies now call local_slot___program_fun and no longer inline the three checks. Audit fresh policy and coverage records before integration. The post adds a constant-size range disjunction to each call and should remove the expanded metadata tests from both heavy proof contexts. Solver cost and success remain unmeasured.

The assignment is critical proof diagnosis under the Astra Max policy. Runtime model, effort, token count and billed cost were unavailable here. I used read-only inspection on guest CPU 1, with no native validation, solver or other job launched or altered.

Inspection ran from approximately 01:37 UTC through 01:40:17 UTC.
