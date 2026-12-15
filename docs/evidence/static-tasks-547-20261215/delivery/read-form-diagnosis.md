# Read_Form proof diagnosis for #418, PR #553

**Try a single Static loop invariant change before the next integrated proof.** The full and independent focused solver inputs both led to a warning-only Z3 reply. No application restriction, executable change, weaker contract, higher solver limit or new trust assumption is indicated.

## Evidence on a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f

The first Linux x86-64 managed full run `20261215T060408-b8630b154d0e` failed after 27,882.586 managed seconds on CPUs 0–3, 5 and 6. I checked the journal, `silver_output_profile.spark`, summary, Why3 files, cache and source. The only unresolved check was `VC_POSTCONDITION` at `src/silver_output_profile.adb:9699:27`. Both flow rows and 15 of 16 proof rows for Read_Form succeeded, including the loop checks, termination and call conditions. The three main attempts reported timeouts of 60 and counterexample CVC5 reported 10. The report identifies a time limit. The outer cache entry includes a stuck giant-step check. This is no validated counterexample. See [the failed receipt](first-full-failed.json) and [the initial checkpoint](diagnose-1349.txt).

The lead's [focused run](diagnose-1359.txt) `20261215T135031-4540a3df7026` selected the whole helper on CPUs 0–7 with the same source and solver policy. It failed at 13:59:45 UTC after 544.725 managed seconds. The same single failure remained among two flow and sixteen proof checks. Its parent and all 163 direct Why3 checksums match the full sessions. Its extra counterexample child matches the first failure too. The focused session XML SHA-256 is `b26eefb4ce8eed9d186b70951f6f524a6cd1be22d2be40a5c3a1f97159e9b802`. The focused SPARK report SHA-256 is `ca7a64e5528cfbe36903d25cbd8a3aa49dec0d1f780876878ec5824825e0c2dc`.

The helper, its model and their surrounding code through line 11700 are identical to the #532 source. The body only adds the task helpers after that point. The spec adds a dependency and task declarations. The full source hashes and generated proof inputs differ. The [seed](cache-seed.json) came from #532 run `20261214T155520-2461d6aa5d38`, whose Read_Form GNAT JSON is byte-identical to the originating session from `20261213T223647-e51b206cfa2b` in `../pr513-version-417`. The latter initially had no sessions or cache entries. Its final Z3 proof reports 67.8401 seconds and 59,948 SPARK steps. Why3 records 48,408,192 Z3 resource steps. A seed reply at `e508f827364325c831da1d2046bd0b48608302ba` contains the two pattern warnings followed by unsat and that same resource count. This association uses the count and timestamp, without reconstruction of the old SMT bytes.

For the originating proof and the failed full run the parent and all 163 direct Why3 checksums match in order. The SHA-256 of their concatenated 32-character hexadecimal checksums is `1e67387bca76ce86662219a276c6c6f2d583f5dc289c20c8998bdceba7e67909`. Only `def'vc.162`, checksum `9d242fd663ed8602de7a5dd11e4cb451`, remains unproved in the failed run. Its extra transformed child is the counterexample query. Equal Why3 checksums do not imply equal solver bytes or equal search cost.

## Cache and time limits

The [earlier #531 problem](https://github.com/berkeleynerd/silver/blob/a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f/docs/evidence/protected-objects-508-20261211/integration-review/cache-budget-531.md) involved a different reader and cross-budget memory failures. Here both policy and lock agree. Neither failed full key below was in the #532 seed inventory. I found no earlier recorded Read_Form failure at this exact check in the tracked narrative evidence.

| Read_Form, entity 78328 | GNATwhy3 key | Check |
| --- | --- | --- |
| #532 seed | `6d246495d0ed076544322dfd970212c11b84bdd2` | 4792 valid |
| First full | `b8f3f955476f82db888da7002d8d05608096be01` | 4825 unproved, stored 12:21:01 UTC |
| First focus | `8acf7ac29655ae330cfa420a2bbeb5f84b02a357` | 13 unproved, stored 13:59:45 UTC |

I recomputed the wrapper keys using the installed version reviewed in #531. SHA-1 covers the salt, input bytes, then concatenated effective arguments, excluding cache path, input filename, `--force` and `-j N`. The GNATwhy3 salt is `salt`. The main solver salt is `60`. Changing workers or forcing analysis alone leaves a matching negative reply reusable.

For the three temporary solver inputs in the lead's focused check I aligned the 10,389 occurrences of generated temporary names in the focused and full Read_Form GNAT JSON files. Eighteen distinct names change, with their numeric suffix increasing by 28,113. I also mapped the single loop variant from 629595 to 43504592. Applying these substitutions in memory to the focused SMT files gives the following predictions for the first full run. Only the Z3 prediction has a stored file. The full temporary inputs were unavailable for separate direct comparison.

| Focused solver file token | Predicted full solver key | First full reply |
| --- | --- | --- |
| Z3 `393dde` | `a45d07bed2e0e23694bbcfe20c534cfb6e7c1376` | 139 bytes of pattern warnings at 12:17:12 UTC |
| CVC5 `4aaf58` | `de42c7f02cb883984b18bad10b90ef871d561c17` | No file |
| Alt-Ergo `97505c` | `03e1b27e0bdb304d900cb2a91034621feee07e14` | No file |

The full outer entry's SHA-256 is `3a21aada48147179ba6a65493be2774e166b9ec998892732a99a96b081956ce7`. The focused Z3 input SHA-256 is `24d2ba36ab24080204937ed0d5aea3fa553a355f93741fe6dca3de3f38e9cfe4`, the reconstructed full input SHA-256 is `8129c9a68238f80fcef3b601a1a89e909c8e50eaa504535fbfbb2ff2e623fb7a`. The separate focused Z3 reply at `c4a37d88f227d4b65ccbf3318cb94889ce885179` appeared at 13:56:02 UTC. It is byte-identical to the warning-only full reply, SHA-256 `1f4b03821f4bd4ac8fff9ac6d5fad9972e64c724caa706fbdfcb27e3d681ef7c`.

The [installed timeout analysis](https://github.com/berkeleynerd/silver/blob/a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f/docs/evidence/bounded-library-packages-416-20261128/native-performance-diagnosis/timeout-semantics.md) applies. The wrapper hash is `4d05cae7a7a0bd20e2df8fa4a152a90bffd4c8d6d71735be593afcc37ec4ee51`. The wrapper uses the configured time as a salt. With zero steps Why3's external CPU guard is four times the configured time plus one second. At 13:55:26 UTC, the lead's three focused processes (3071473, 3071475 and 3071479) all had 241-second CPU limits and 4,194,304,000-byte address-space limits on CPUs 0–7. They were still active at 13:55:56, with CPU times of 235, 234 and 232 seconds. The 60-second timeout report can be normalized. These observations cannot establish the first full process times, an exact cause of differing solver performance or host contention.

## Minimal repair and its domain

In [Read_Form](https://github.com/berkeleynerd/silver/blob/a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f/src/silver_output_profile.adb#L9697), leave the executable lines, signature, existing positive-position/validity invariant, loop variant and Static postcondition intact. Replace only the second invariant's expression at 9713–9714.

```ada
            pragma Loop_Invariant (Static =>
              Scan_Suffix (Text, Form, Next_Token, Scan)
              = Form_Result (Source, Form));
```

The focused Z3 task compares the initial suffix to the current suffix at lines 49668–49683 and 50142–50157. Its final goal at 50503–50505 compares the returned scan to Form_Result in the opposite orientation. The generated `bool_eq36` at 2712 tests the full parser state and both Booleans via Ada equality, including quantified array comparisons. Matching the return order and exact model operand removes the need to derive symmetry of this large equality at the merged exits. This hypothesis is checkable on the changed obligations.

* Inputs remain all Strings, including non-1 lower bounds, null and overlong Strings, and both forms. Length failures return Invalid_Scan before normalization. The two content guards similarly give the model's Invalid_Scan.
* At entry the guards hold, Text is Normalized (Source), Scan is Initial_Scan and Next_Token is 1. Thus Form_Result equals the initial suffix. Tokens has lower bound 1 and length 1 through 100.
* One suffix unfolding matches Scan_Step on precisely the current token and old scan. On a zero-position successor, the next suffix returns canonical Invalid_Scan, regardless of other fields. On a positive successor, incrementing the index preserves the new invariant. The successor lies in 2 through 101. Scan_Step guarantees state validity.
* At exhaustion the suffix's terminal test uses Trivia_End. Skip_At's Static postcondition at 390–392 gives Trivia_End at a positive position and bounds it by Text'Last + 1. Thus the executable comparison is equivalent to the model test, including trailing trivia, trailing nontrivia and EOF.

If the invariant succeeds but the merged postcondition remains expensive, expose the exact equality on the zero-position branch and the final conditional via separate Static assertions. Preserve the guard preconditions. See the [pinned guide](https://github.com/berkeleynerd/silver/blob/a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f/references/spark/16.1/docs/ug/en/appendix/additional_annotate_pragmas.rst#L704).

## Fallback only if the focused evidence warrants it

If structural equality still dominates, use the existing checked logical equality at line 3390 and its conversion lemma at 3433 in a Static ghost comparison and conversion lemma for Scan_Result.

```ada
   function Same_Scan (Left, Right : Scan_Result) return Boolean is
     (Same_Parser_State (Left.State, Right.State)
      and then Left.Assigned = Right.Assigned
      and then Left.Output = Right.Output)
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);

   procedure Lemma_Scan_Equality (Left, Right : Scan_Result)
     with Ghost => Static, Global => null,
       Pre => Same_Scan (Left, Right),
       Post => Left = Right
   is
   begin
      Lemma_Parser_State_Equality (Left.State, Right.State);
   end Lemma_Scan_Equality;
```

Scan_Result has exactly these three components. Verify the new comparison and lemma as standalone helpers. If needed, assert `Same_Parser_State (Left.State, Right.State)` or the two Boolean equalities separately inside the lemma. Use `Same_Scan (Scan_Suffix (Text, Form, Next_Token, Scan), Form_Result (Source, Form))` in the Static invariant. At each invalid return have `Lemma_Scan_Equality (Invalid_Scan, Form_Result (Source, Form))` establish the exact Ada equality. For the final return use the existing conditional expression verbatim as the first ghost argument, with the same second argument. The profile's public contracts, runtime behavior and full-domain goals must remain intact. This larger fallback would require a wider source-shape update and more proof checks.

## Validation impact

*Delivery note added after the diagnosis.* The cache staging alternative below was never used. The source repair changed the proof input. Both failed receipts and the original cache entries were retained. See the [focused repair](focused.md) and the [integrated result](README.md#native-compiler).

The lead's proposed cache staging plan preserves the failed state, independently hashes the private copy, omits both failed full keys, and imports no focused results, reports or sessions. Its input equality check should precede any edit to that verifier worktree. Retain both failed runs. On changed source the keys normally change anyway. Use canonical policy and inspect actual attempts and coverage.

Record the second failure, changed proof hypothesis and next focused selector in the existing task history. Check the whole helper with `python3 scripts/dev.py prove --task '#550' --subprogram silver_output_profile.adb:9697` using managed resources. Review flow, all runtime and call checks, both invariant checks, variant, postcondition and actual helper ownership. Check applicability for Form_Result, Scan_Suffix, Scan_Step, Skip_At and the unchanged selectors before integrating. The public contract remains exactly the one imported by the Lean metadata, direct-use and single-form arguments.

Mirror the changed token sequence in [ReviewedOutputShape.outputImplementationPart10](https://github.com/berkeleynerd/silver/blob/a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f/proof/Silver/ReviewedOutputShape.lean#L5977) without moving adjacent part boundaries. Check unchanged executable tokens and exact changed Static expression together. The managed Lean runner regenerates OutputBodyCertificate and the eight line candidates. Focus on Silver.OutputSourceBridge, Silver.ScalarInitializerSingleSourceChecks, Silver.ProcedureMetadataSourceChecks and Silver.ProcedureDirectUsesSourceChecks. Refresh complete native coverage, provenance, Lean source correspondence, build and affected regression evidence on stable bytes. No focused result alone establishes completion.

## Review record

Read-only diagnosis for #550 under #418, PR #553 at `a17fcdb8bf`. The role selects GPT-6.3 Astra Max. The live catalog offered GPT-6.3 Astra and GPT-6.2 Sol as newest in the two families. The runtime identifies the GPT-6 family only. Exact live backend and effort, tokens and costs were unavailable. Linux observations ran from 13:49:46 through 14:00:23 UTC on 2026-12-15. I launched no proof, build, test or managed job, reserved no workers, made no source or cache edit and wrote only this note. The lead owns implementation, focused validation, complete evidence and publication. This review establishes no success for the proposed change.
