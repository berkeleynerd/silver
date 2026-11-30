# Original initialization and Main String bounds — #430 / #431

This record follows implementation base `0fc1527c41fe93d6b84b44b429abaeb9bbc71971`
in the retained Linux semantic worktree. It records proof-only repairs requested
by the final-chain review of #416. The native sources, generators, policy and
`OriginalTools.ToolContract` are unchanged. Root owns issue disposition,
primary integration and publication.

## Implementation

- #430 evaluates original specification constant RHSs and private state RHSs in
  declaration order. Each expression reads the paired Integer/Boolean values
  produced by its preceding source prefix. Native acceptance derives every
  prefix-fitting assertion. The public values seed Main; private writes use
  the original state ordinals and equal `initializeFrom` for arbitrary backing.
  The endpoint derives equality between this execution and `Program.execution`
  for every runtime argument list. Existing conditional single-row facts remain.
- #431 supplies application statement String-bounds semantics, path inclusion,
  safety and original Main source correspondence. `BodyBounds source.checks`
  quantifies over every retained original argument/fallback witness, every
  runtime argument list and every backing bounds store. Both original-source
  endpoints retain this conclusion and `SourceInitialized`.
- The four #431 modules match isolated checked peer commit
  `4f07cfeaf1f0accae58291195a8527484b16fb30`. The semantic worktree is the sole
  validation writer. Guarded application and subsequent peer repair records
  identify all preimages and copied bytes.

These changes add no project axiom, fitting assumption at the accepted-program
endpoint, input restriction, obligation exclusion or change to the external tool
contract. The Boolean runtime view preserves the existing index-zero aliasing
behavior rather than assuming it remains false.

## Retained runs

| Run | Scope | Actual result |
| --- | --- | --- |
| `20261128T234803-805bb23cfc5a` | Six baseline package/source targets on unchanged `0fc1527c41` | Passed; 1,466 modules, 196,124 declarations; outer exit 0. Retained under the November 28 `final-lean` packet. This is focused evidence. |
| `20261129T034211-3970555c2efa` | Ordered-store helper and four String-bounds helpers | Failed; explicit Integer list namespace, empty-goal simplification and initializer-base reduction errors; two peer empty `StatementsBoundsOrigin` cases. No successful audit. |
| `20261129T034836-e186ba3a851e` | The same five complete helper modules | Passed; fresh audit of 92,405 declarations; outer exit 0. Changed OriginalInitialization and OriginalAssembly, plus dependent OriginalValues, are present in the audited dependencies. |
| `20261129T035021-5d522077bd72` | Ordered original elaboration fold and its dependencies | Failed solely at the `imported_value_tables` proof tail: equality proofs were supplied after simplification had reduced the goals to `True`. No successful audit. |
| `20261129T035203-7a39d16545e7` | The same complete ordered-fold module | Passed; 988 modules, 92,254 declarations; outer exit 0. Prefix fitting, source row order, public store transport and arbitrary-backing persistent-store equality are included. |
| `20261129T035401-34789d7a45ef` | OriginalAssurance, OriginalToolAssurance and OriginalSourceAssurance | Passed; 1,149 modules, 178,760 declarations; outer exit 0. All eleven new/changed repair modules are present in the fresh audit. |
| `20261129T040257-f0340f7c985a` | Complete project with provenance requested | Failed in build on the stale independent Boolean declaration token fixture. The Image template body certificate completed in 880 seconds; successful objects were preserved. Build took 920.918 seconds, outer exit 1; no fresh audit or completed provenance. |
| `20261129T042115-d3692d57a58d` | Corrected Boolean declaration candidate, complete source check and native semantic library | Passed; 290 modules, 32,546 declarations; outer exit 0. All three independent-review validation targets passed on the exact reviewed fixture bytes. |
| `20261129T042410-aab88f744c07` | Complete cached project, fresh whole-project audit and provenance | Passed on `fa36cfc2921fb96696c8e3ce7672494c03781c93`; 1,669 modules and 219,642 declarations, all twelve changed proof modules, only permitted foundations; outer exit 0. |

Each repair terminal packet retains the actual managed events/log and any genuine
successful audit, plus the durable tmux driver, launch record and explicit outer
exit. All 1,779 captured source inputs and both tool executables were rehashed
unchanged before any subsequent code mutation or run. The first five-helper
failure remains a failure even though three String-bounds modules compiled in
that batch. The interrupted baseline run `20261128T233215-68b7e22ab5dd` remains
separately retained without a finish, audit or outer-exit success claim.

Repair gates so far used automatic eight workers/eight Lean threads with CPUs
0–7 and a 16,384 MiB per-process ceiling. Cached successful objects are retained;
there has been no clean build or independent kernel replay. These small focused
gates do not establish complete project assurance.

## Current validation boundary

The complete helper contracts, ordered-fold module and all three affected source
assurance consumers passed. Independent critical delta review accepted exact
implementation `3445695ae27244b5e73257d2f20775b2b420d261` for both #430 and #431,
with no new findings. The [acceptance record](accepted-review.json) identifies
the [verbatim retained review](independent-review.original.md.gz), its hash and
its actual scope. The reviewer independently rehashed all captured sources and
tools, inspected the source/runtime joins and used zero proof workers. Selected
settings were GPT-6 Astra / Max; actual runtime settings and token/cost telemetry
were not independently exposed. Static review and input verification took
3 minutes 32 seconds.

These focused successes and reviewer acceptance satisfied the prerequisites for
the first complete cached Lean/provenance checkpoint. Its actual allocation was
three workers/three threads on CPUs 0–2, with 16,384 MiB per process and at least
12,288 MiB headroom from 62,222 MiB available at launch. The managed grant also
narrowed CPU affinity; the explicit resource reason records this. A routine
monitor selected GPT-6.1 Sol / High retained the terminal failure, all captured
inputs and resource release before the subsequent correction. The failed full
run has no successful complete audit/provenance claim.

The failure was an independently extracted fixture missing the four Boolean
binding defaults `0, 0, False, False`. The authoritative native body, typed
renderer, evaluator, binding defaults and native import-meaning theorem already
agreed. Independent Astra Max review compared the full native implementation
and semantic append, accepted the exact eight-token correction, and required
the three focused targets above. See the
[diagnosis](boolean-candidate-repair/diagnosis-before-application.json),
[guarded application and review](boolean-candidate-repair/guarded-application-and-review.json)
and [verbatim review](boolean-candidate-repair/independent-review.original.md.gz).
The correction changes no native code, model, contract, behavior or obligation.
The review's three focused checks subsequently passed; this is not a pin-only
correspondence claim.

Complete Lean/provenance **passed** on the final implementation
`fa36cfc2921fb96696c8e3ce7672494c03781c93`. The
[terminal review](20261129T042410-aab88f744c07/terminal-review.json) records
successful complete source/module coverage, the fresh axiom audit and full
provenance. The build reused the retained source certificates and took
13.887 seconds; the freshly executed audit took 7.480 seconds. Managed duration
was 40.479 seconds. Actual allocation returned to automatic eight workers/eight
threads on CPUs 0–7, with 16,384 MiB per process, after the cache inventory showed
only the audit object missing. Lake still validated every dependency.

The independent terminal recheck matched all 1,779 authoritative source inputs,
both tools, all 1,671 workspace inputs and all 10,006 compiled artifacts, including
complete inventories. This supplements the runner's artifact-stability check
during the audit. All twelve changed modules are present in the fresh complete
module list. This is an incremental Linux check, with no clean build or optional
independent kernel replay. Both exact reviewed deltas and their focused
validation are identified in the terminal review without inventing a review of
a later-created commit identifier.

The [resource release](20261129T042410-aab88f744c07/resource-release.json)
confirmed zero active runs/reservations and no remaining runner, launcher or proof
processes. The [native handoff preflight](native-ready-after-complete.json)
then rehashed all 2,671 native inputs and twelve tools and matched all 154 tracked
native inputs to the semantic working files and implementation commit. The native
owner accepted the handoff and started its prepared durable warm-audit launcher.
Final complete native assurance, primary integration and delivery remain separate
pending work owned by that workstream and the lead.

The [primary comparison](primary-before-integration.json) checked 1,824 tracked
or new `src/`, `proof/` and `scripts/` paths against primary
`ceebf071b97f7a59f4663f6c5cdfb9e526502653` in `tmp/named-array-parameters-410`.
At that comparison, only the eleven owned proof repairs differed. The later
fixture correction adds one existing proof-file difference. This establishes
patch scope; it does not claim validation of the not-yet-integrated primary
revision.

Selected proof design/diagnosis policy is Astra Max; this thread's actual live
model/effort and token/cost measurements are unavailable. Managed native tool
durations are recorded per run and are not agent elapsed-time measurements.
There is no live harness goal, and CLI memory has not been updated.
