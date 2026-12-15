# Independent terminal Linux native review for PR #513

**Accepted for compiler Bronze and Silver verification.** I reviewed candidate
`5e8a4a7a2e472e8a54b349bb519e18dc04624581` against Linux x86-64
[full run](native-full-531.json) `20261213T223647-e51b206cfa2b` at
`006bd7af114ff5feadc709bc6dd4d4e1a5884c5d`. I found no blocking defect.

I independently rehashed the 2,724 captured inputs and 12 binaries shared
by build `20261213T222258-23c2cf07fa3e`, the reader focus and full proof.
All 156 tracked inputs matched Git blobs at both revisions. The three
generated units matched the previous validator after root substitution.
I decoded all six embedded runtime files and matched their source bytes.
All 84 archived reports matched the live files and completed manifest.

## Complete audit

I reconstructed all 30,122 SARIF rows from the 82 SPARK reports, including
logical owners, locations, messages and multiplicities. Text coverage agreed
on 1,430 fully analyzed entities and the 18 imported and 62 vendor exceptions.
All 2,457 claims had local owners. The 34,370 premise occurrences resolved
to covered declarations or documented external operations.
All [2,324 flow and 20,980 proof checks](native-obligations-531.json)
passed without skips, justifications or suppressions. The 470 external
markers were confined to [diagnostic notes](native-diagnostics-531.json).
Every one of 66,376 reported attempt groups had a valid answer. All 1,148
Why3 sessions showed proved goals, including a valid result at every leaf.

The 68 focused selections and 16 supplemental declaration checks matched
within scope. I flagged a wording correction that the lead applied in
[the summary](native-full-531.md). The 2,568 unchanged and 435 relocated
coordinates count the profile body. All 22 specification coordinates also
matched. Earlier selections retain their original budgets.

For [#530](independent-530.md), the full reader matched
`20261213T222329-b92a7a1e28a1` on all 28 entities, 239 checks, 11 diagnostics
and 42 claims with 203 premises. Four independent dependency checks and
three range/index checks replaced ten caller rows. All four procedures
retain unrestricted formal domains. Their new runtime-safety claims are
premise-free. Five contextual notices elsewhere concern unchanged private
helpers in the driver and Image model. Their coverage remains at calls.

## Fresh declaration proof

I recomputed the policy and lock keys. The ordinary forced all-unit run
recorded empty initial sessions and cache. Session metadata confirmed the
60-second timeout option and 4,000 MiB external solver budget. Linux
address-limit samples agreed. Both earlier full audits remain failed at check 1949.
The [fresh result](declaration-531.json) matches the previous full generated
input and all 194 focused split checksums. Alt-Ergo proved the last equality
in 203.054 seconds. The old cache retains the memory error.

This read-only review relies on [local tool and producer assumptions](../../../trusted-boundary.md).
I launched no proofs, builds or tests. Lean correspondence and overall
delivery have separate reviews. On December 14, 2026, inspection took at
least 447 seconds from 06:20:30 to 06:27:57 UTC. GPT-6.3 Astra Max was
selected. Only the GPT-6 family was runtime-confirmed. Exact variant,
effort, tokens, CPU time and cost were unavailable.
