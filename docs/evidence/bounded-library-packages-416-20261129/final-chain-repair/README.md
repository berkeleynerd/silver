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
assurance consumers passed. Independent combined delta review, complete
Lean/provenance and final complete native audit remain required. Both repairs'
focused success and independent reviewer acceptance authorize the already-requested
complete cached Lean/provenance checkpoint.

The [primary comparison](primary-before-integration.json) checked 1,824 tracked
or new `src/`, `proof/` and `scripts/` paths against primary
`ceebf071b97f7a59f4663f6c5cdfb9e526502653` in `tmp/named-array-parameters-410`.
Only these eleven owned proof repairs differ. This establishes patch scope;
it does not claim validation of the not-yet-integrated primary revision.

Selected proof design/diagnosis policy is Astra Max; this thread's actual live
model/effort and token/cost measurements are unavailable. Managed native tool
durations are recorded per run and are not agent elapsed-time measurements.
There is no live harness goal, and CLI memory has not been updated.
