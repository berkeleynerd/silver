# Read_Form diagnosis for #598, #420 and draft PR #593

**Keep the full result equality.** I found a timeout in the proof of the same refinement that passed in #418 and #419. The helper source and Why3 goal checksums match across the three runs. Both #420 Z3 calls retained only warnings. I recommend isolating the successor of the scan step in a checked Static assertion. The original #418 repair is already present. The full native audit still needs a successful result on the delivery inputs.

## Evidence observed on 2026-12-17 UTC

I reviewed Linux x86-64 source `e29c5d2de1b771ab5671bfe09534f360dcd67260` in `clock-stage-420` against the frozen `clock-420` tree. The Ada body SHA-256 in both trees is `38025b55d94c1185944d460a753ac1665a4e454d82544135161e0899a6e4b832`. Lines 9614–9806 inclusive, with their newlines, hash to `d5da490bcf77788964f9356161aeaca1ba6eca43936b6a2da144c93d9d6451f5` in #420, #419 donor `d9a37489c5eb2cb34a57b4a814607324b8d492df` and repaired #418 `337427a7f0e26aa8cf12694a4d8516839cdc107c`. This includes `Scan_Step`, `Scan_Suffix`, `Form_Result`, `Read_Form` and the selector code. The earlier #418 failure used a different invariant and a different split goal, `def'vc.162`. Its repair made the right operand of the invariant exactly `Form_Result (Source, Form)`.

In full run `20261217T040553-3100db0517df`, GNAT JSON has check 4827, `VC_POSTCONDITION` at `silver_output_profile.adb:9699:27`. The `silver_output_profile__read_form` session leaves `def'vc.126` open, checksum `4a0bde8dc54df5c6276aec471e50511d`. The other 126 direct goals have proved status. Alt-Ergo, CVC5 and Z3 show timeout with configured time 60 and memory 4,000 MiB. The additional `introduce_premises` CVC5 counterexample child times out at setting 10. There is no validated counterexample. The session XML and shapes SHA-256 values are `b87c918e4474844ed9cc0dc2d48becf83312cb486eae82868ab544e1c6ec0470` and `d7b6925503b712d6da9907d50940ecf3a02a3a449b6b55e652aac93c38bd8c4e`. This is a helper diagnosis while the integrated run continues, without a conclusion about other units or terminal audit status.

The prior two full sessions and this one have the same parent and all 127 direct checksums in order. Their concatenated lowercase hexadecimal digests, without separators, have SHA-256 `fd913a42082560e56fa49edc00eafa0c9a3fc5e2caf127e302cda5c7b4b40467`. The current two `.bak` hashes match the donor session pair in `session-seed.json` and the donor workspace. The donor had a valid Z3 answer and two high failures for the last goal. The matching saved proof did not by itself discharge the current run.

### Generated inputs and replies

The #419 and #420 GNAT JSON orders each contain 29,956,603 bytes. The respective SHA-256 values are `6c606ca7432d0060b627c31a69ce78d8d94d0faa3bd74b803306848d63396f5a` and `be2c52981d9b4edc467ad23cfe5f4332d197e278efaa4b2086e1308afa046c19`. I obtained byte equality in memory by accounting for these differences.

- The 637,676 node numbers following `W_*` kinds move by 2,938. The single `Loop 243261` label becomes `Loop 243406`.
- In the same traversal order, 4,183 distinct identifiers matching `[Tt]emp___[a-zA-Z_]*[0-9]+` map bijectively. Of 12,360 occurrences, 10,416 numeric suffixes decrease by one, 39 increase by 18, and 1,905 stay the same.
- The `GP_Pretty_Ada` and `model_trace` numbers align by identifier, and 274 lists of `model_*` and `name:` labels have a different order. Sorting only those label lists after mapping the IDs gives the same bytes. This comparison is diagnostic only. I made no change to proof inputs or results.

The lead captured the focused Z3 input `520915-why_968515_silver_output_profile-T-defqtvc.smt2` from isolated run `20261217T150158-35413e71d3dd`. I used its original bytes for the focus and mapped generated temporary names for the three full runs, matching the JSON names by occurrence, preserving case and Why3's extra suffix `1` on a repeated temporary. In #420 the full task shifts the affected 69 SMT occurrences by 28,118 in the numeric part of the source name. Seven of those carry the extra suffix. Applying the same method to the older full tasks also accounts for changes to declaration temporaries.

I computed SHA-1 over `60`, the SMT bytes and `z3-smt2-stsmt.arith.solver=6` concatenated in that order, using the command spelling in `why3.conf`. All four keys identify saved replies in their own policy and lock directories. Only the focused SMT was directly captured. The other three are reconstructions corroborated by the cache hits and the successful sessions' resource counts.

| Input | Z3 inner key | Stored reply |
| --- | --- | --- |
| #418 repaired full | `22abdb0c2823340b1136b2bb0bf7bdcbb29dac9a` | Warnings, unsat, 20,150,990 resource steps |
| #419 full, donor run `20261216T202341-4e4ee65c8fe6` | `194a53a2692ec13496030d2653449303cc67dd55` | Warnings, unsat, 20,151,141 resource steps |
| #420 full | `ca5df269c01c7a1187722346dfcd4b3e696fce3b` | Two warnings only, 14:26:23 UTC |
| #420 focused | `2e7cd4a4bde309fd91cd2fcf0e4d7da225492f9c` | Two warnings only, 15:08:02 UTC |

The captured and reconstructed #420 SMT SHA-256 values are `18227141ec7f1181c1247db0a8104732249d35cba39f3efdd6a5af9f74986feb` and `c1783a701272f20e84c7597db77c0d837c2005aceaa27c6b8fa24e8121f80f29` respectively. The two warning-only replies each have 139 bytes and SHA-256 `1f4b03821f4bd4ac8fff9ac6d5fad9972e64c724caa706fbdfcb27e3d681ef7c`. The #420 full key is absent from the seed inventory. The same pattern warnings also preceded both earlier successes. I see evidence of search sensitivity across generated inputs. This comparison does not isolate the cause, establish CPU use from timeout labels or implicate a different solver policy.

## Smallest focused change

The captured Z3 input defines the full scan equality at lines 2712–2726. It compares the whole parser state, including arrays, and the `Assigned` and `Output` flags. The goal at 50481–50483 compares the returned record with the model. The two loop-exit paths have the suffix equality on the **pre-step** scan at 49654–49663 and 50124–50133. Both then take `Scan_Step`. On one path the new position is zero. On the other the index advances beyond the bound and exits, before reaching the invariant again. The final equality must recover that step in a context containing all of the guards and both exits.

First try one common assertion immediately after `Scan := Scan_Step (...)` at 9716, before the zero-position branch.

```ada
            pragma Assert (Static =>
              Scan_Suffix (Text, Form, Next_Token + 1, Scan)
              = Form_Result (Source, Form));
```

This asks for the already needed next suffix even on the last and failing iterations. It leaves the executable tokens, both invariants, variant, model and contract intact. The extra suffix call also needs the range and validity facts. GNATprove must prove each new check. The pinned SPARK 16.1 LRM, `references/spark/16.1/docs/lrm/source/exceptions.rst` lines 225–231, gives the dynamic semantics of Static assertions.

- All Strings, including arbitrary legal bounds, empty and oversized inputs, and both forms remain in scope. Invalid lengths return the canonical failure before normalization. The character and work-budget guards mirror the same normalized predicates as `Form_Result`.
- At entry the normalized text, index 1 and initial scan yield the model. In the loop the current scan position is positive and the current index is within the token sequence. `Tokens` starts at 1 and has length 1 through 100. The new index lies in 2 through 101. The `Scan_Step` postcondition supplies `Valid_State` including when the position is zero.
- One recursive unfolding substitutes exactly the old scan, selected token and successor scan in the assertion. The zero case then reduces to `Invalid_Scan` including both false flags, regardless of other successor fields. On the continuing path the new equality is the existing invariant after the increment.
- At exhaustion the suffix uses `Trivia_End = Text'Last + 1`. Positive position and the contract of `Skip_At` at 386–392 make this equivalent to the executable `> Text'Last` test, covering EOF, trailing trivia and any remaining nontrivia.

If the merged postcondition still dominates after this assertion proves, make the exact equality available separately inside the zero-position branch and immediately before the final conditional return. The two candidate assertions follow in that order, at their separate sites.

```ada
               pragma Assert (Static => Invalid_Scan = Form_Result (Source, Form));

         pragma Assert (Static =>
           (if Skip_At (Text, Scan.State.Position) > Text'Last then Scan else Invalid_Scan)
           = Form_Result (Source, Form));
```

If the evidence points to an earlier guard, use the failure equality inside that guard. Keep normalization below the length guard. Reassess any failed new assertion before trying a broader rewrite. The checked `Same_Parser_State` and `Lemma_Parser_State_Equality` pattern at 3390 and 3433 is a larger fallback if the full structural equality remains expensive. A logical equality on `Scan_Result` would require the state and both flags, a visible verified SPARK body and a checked conversion back to Ada equality. Every new helper would itself need whole-contract verification. No assumed equality, domain restriction, changed solver limit or executable change is warranted.

## Scope of verification and reuse

- A proof edit is unnecessary if the exact original bytes can be verified under the unchanged policy in a successful full audit. The current evidence favors a local proof repair over a blind rerun. A narrower selector, a historical proof of a matching Why3 checksum, or a renamed cache entry cannot complete the current full audit. Preserve the failed evidence. In a deliberate fresh comparison, isolate any matching negative outer GNATwhy3 and inner solver entries while retaining their original bytes. A changed task normally gets a new key. Keep focused and exploratory evidence separate and let the tool decide matching reuse. Worker changes alone need not change the keys.
- Record the open check, attempted changes, next hypothesis and whole selector in the existing task history. Use `scripts/dev.py prove --subprogram silver_output_profile.adb:9697` with the actual managed share and unchanged final policy. Audit coverage of the entire helper, including both flow rows, contracts, runtime checks, invariants, termination, variant and new assertion obligations. Check all selected report groups and sites. Reconcile any moved locations, changed multiplicities and dependency rows. Review applicability for `Normalized`, `Allowed_Source`, `Within_Work_Budget`, `Valid_State`, `Tokens`, `Scan_Step`, `Scan_Suffix`, `Form_Result`, `Skip_At` and the seven callers `Local_Functions`, `Local_Procedures`, `Direct_Uses`, `Accepts`, `Uses_Arguments`, `Uses_Assignment` and `Uses_Output`. Existing matching evidence can cover unchanged contracts and dependencies.
- For an Ada edit, compare executable tokens after removing only the reviewed Static delta. Update `ReviewedOutputShape.outputImplementationPart10` at the matching token positions, preserving adjacent parts. Regenerate and check the exact `OutputBodyCertificate` and affected `OutputBodyLines0` through `OutputBodyLines7` candidate bytes. The binding and certified body must reconstruct the actual final file and `OutputSourceBridge.actual_complete_shape` must match. The single-form, procedure metadata and direct-use checks import the existing equality. Include the current periodic delivery argument when choosing focused targets. Complete the managed native build, forced full proof and fresh provenance audit and the complete Lean source and axiom audit on the stable final inputs. Previous successful objects may be reused when applicable.
- The reviewed test inventory for `e29c5d2de1` has 1,116 methods. An annotation can change binder stamps, generated locations, debug data and linked bytes. The #418 evidence in `docs/evidence/static-tasks-547-20261215/delivery/regression-proof-delta.md` accounted for its own rebuilt binaries and earlier inventory only. Reconcile the actual final inputs, generated artifacts, tests, native probes, fixture compilers, installed compiler and adapter, and any prior production claims depending on them. A shifted source line can affect runtime diagnostic bytes. A matching instruction section alone cannot justify retaining installed-compiler results. Independently review every retained method and rerun all affected or uncertain tests, using the full suite if applicability cannot be established. The scratch reconciliation scripts currently bind particular runs and pins, including `confirm-inputs420.py` at `e29c5d2de1`. Account explicitly for any new pin, source delta, successful run and cache origin.

## Review record

GPT-6.3 Astra at Max was selected for this independent diagnosis. The runtime identifies the GPT-6 family. Exact runtime model, effort, token and cost measurements are unavailable to this reviewer. Inspection ran on 2026-12-17 from the first recorded time of 15:01:03 UTC through 15:10:16 UTC, at least 553 seconds elapsed. I read and compared retained source, sessions, orders, the lead's captured solver input and the corresponding cache entries on CPU 6. I launched no proof, build, test or managed job, reserved no workers, and changed only this note. At that cutoff both live runs still lacked terminal records. The suggested proof change remains unverified. Implementation, managed validation, independent closing review and any readiness decision remain separate.
