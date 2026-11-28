# Native 60-second whole-helper probes — 2026-11-28

The owner authorized doubling useful timeouts. Lead authorized an isolated
canonical probe using prepared policy commit `2b85e2654a`, preserving the active
primary unit run and its captured 30-second inputs/cache. This packet records
an unsuccessful complete helper check; it is not a language capability or
compiler-assurance completion claim.

## Array_Declaration_Model

Canonical run `20261128T051819-97c12be5e24a` selected the declaration at
`silver_output_profile.adb:2193` with the prepared final-policy options, including
three provers and `--timeout=60`. It ended in failure after **2,246.569 seconds**
(37.44 minutes). Two requested/actual/automatic workers used CPUs 6–7. The
private focused namespace `97769bfda44bef44` was initialized empty; no primary
objects, sessions or proof cache were copied or shared.

The selector works independently: the final report has exactly one entity,
`Silver_Output_Profile.Array_Declaration_Model`, with `spark` coverage `all`.
Analysis reached `PROGRESS_PROOF` / `STOP_REASON_NONE`, with no skipped checks
or assumptions. Both flow checks and 57 of 60 proof checks succeeded. The three
remaining rows are **range checks**, not the `Name_Is` preconditions themselves:

| Source location | Final rule and diagnostic |
| --- | --- |
| 2262:73 | `VC_RANGE_CHECK`: cannot prove lower bound for `Type_First` |
| 2263:73 | `VC_RANGE_CHECK`: cannot prove lower bound for `Type_First` |
| 2264:75 | `VC_RANGE_CHECK`: cannot prove lower bound for `Type_First` |

These are the calls to `Name_Is` under Integer/Boolean/Character hiding guards.
The full declared domain was checked: `Text'First = 1`, source length within the
existing bounds, and `Valid_State (Text, State)`, including permitted invalid/zero
parser states. No precondition, body, domain or obligation was changed.

At each failing row CVC5 and Alt-Ergo report `Timeout` with normalized time 60;
Z3 reports `Out of memory` with reported times 157.234, 137.797 and 197.003
seconds respectively. CVC5 counterexample attempts report `Timeout` 10. No
counterexample result was produced. These report times are not a fresh-CPU
accounting sum; [the installed timeout trace](../native-performance-diagnosis/timeout-semantics.md)
explains the 241-second process guard and timeout-time normalization.

All **2,671 captured inputs** matched an independent rehash after termination.
All checked-in Ada/GPR bytes and 11 native tool executable hashes matched the primary
baseline before launch; the private generated installation paths and package
index differences were explicitly recorded in the
[input comparison](../native-performance-diagnosis/isolated-input-comparison.json).
This was a new installation and policy namespace, so its duration is not a
controlled comparison with the broad warm 30-second unit run.

The [run summary](20261128T051819-97c12be5e24a/summary.json) contains exact input
hashes, allocation, coverage, every unresolved report row and retained artifact
hashes. Compressed artifacts beside it include complete events/logs, selected
`.spark`, SARIF/text reports, exact native/generated source copies, and the
helper's Why3 input/session/shapes. The only script used for retention lives in
private `tmp/`, outside proof-provenance inputs.

## Diagnostic checkpoint and next check

The higher timeout did not discharge these checks and exposed Z3's configured
memory limit as an additional limit. No further resource increase or repeat of
this unchanged helper is inferred. The matching `Array_Declaration_At` guards
and the provisional Parameter_Step / Procedure_Parameter_Step roots remain
outstanding; no follow-on expensive check was started before reassessment with
the lead. CPUs 6–7 were released at this terminal boundary.

A focused contract-fact hypothesis is to export success span facts from the
existing type readers without changing bodies or domains. `Scalar_Type_At`
currently exports `After = 0` or `After > Position`, and `Array_Type_At` exports
only a count bound; neither explicitly exports a positive input position on
success. Positivity and, for the parameter readers, `Skip_At (Text, Position) <
After` may avoid asking every caller to rediscover those facts through the large
inlined parser context. This is a hypothesis requiring complete callee/caller
proof and source correspondence, not an implemented or validated repair.

The original unit run remains active and unchanged. Its final mapped obligations
and the 58-name independent-coverage inventory must still be reconciled. The
lead controls the primary terminal boundary, prepared timeout-policy integration,
native source ownership and subsequent proof plan.
