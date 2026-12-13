# Solver cache reuse across compiler memory limits

[Finding #531](https://github.com/berkeleynerd/silver/issues/531) concerns
one postcondition in the [Linux compiler audit](native-coverage-530.md).
The full invocation on `b3d18d380a` requested 4,000 MiB but reused negative
answers saved with the earlier 1,000 MiB budget. It provides no measurement
of the memory these three attempts would need with a fresh cache. The
[focused proof](compiler-budget-513.md) in its independent workspace succeeded.
There was no evidence of a falsely accepted proof.

## Matching the obligation

All three runs used the same declaration reader and the same twelve tool
hashes. The Why3 checksums agreed for the parent and all 194 split goals.
Goal `def'vc.193` has checksum `0656a6c127fb7d4400dff00ca29122b7`.
It requires the returned state to equal the declaration scan on the initial
state. In each full run this is check 1949 for entity 34190. The focused
run numbers it 11. The remaining 193 goals passed in each session.

| Linux run | Alt-Ergo | CVC5 | Z3 |
| --- | --- | --- | --- |
| `20261213T032836-14d24d2ab52e`, original full | Timeout, 60 s | Out of memory, 127.861 s | Out of memory, 219.449 s |
| `20261213T140456-56a1ac929c99`, focused | Valid, 208.577 s | Signaled | Signaled |
| `20261213T154834-e00aeb9308d3`, later full | Unrecognized answer, 0.015504 s | Out of memory, 0.013224 s | Out of memory, 0.006562 s |

These are GNATwhy3 attempt records. The original raw Alt-Ergo reply
reports an out-of-memory exception, which the first and second full runs
classified differently. The focused Alt-Ergo output itself reports
208.5477 seconds and 2,091,198 steps. A signaled attempt by another solver
does not identify its cause.

## How the earlier replies were identified

The Linux GNATprove 16.1 wrapper used different keys for the GNATwhy3
invocations. The command includes the memory limit. The nested calls
to the three solvers pass a timeout, input and solver arguments to
`spark_memcached_wrapper`. The OS enforces the address-space limit
separately. The nested keys therefore omit that limit.

The independent diagnosis reproduced the keys using SHA-1 over the
wrapper's first argument, input file bytes and concatenated effective
arguments, excluding the cache path and input filename. The wrapper uses
`salt` for GNATwhy3 and `60` for these three solver calls. Both full outer
entries are present under the same Alire lock. The first is
`21bb54f3db4903f1952b9326050a139cf81dcba1`, the second
`0da250ffd0c8b82cd799cd545837edb4ed2ccedd`.

The temporary full solver inputs had been removed. The reviewer reconstructed
them from the focused captures using the sixteen differing temporary names
and the loop variant identifier in the two generated Why3 files. The
following entries were present in the preserved cache before the second
full command began at 15:48 UTC on December 13.

| Solver | Reconstructed key | Original file time UTC | Cached reply |
| --- | --- | --- | --- |
| Alt-Ergo | `e7fc40b1c59c477d75bc96444baca2fcfdd43031` | 08:26:52 | Out-of-memory exception |
| CVC5 | `9fd3c7c350b39c037746ddc0f664adada9a03fa8` | 08:26:53 | Allocation failure, 5,768,324 resource units |
| Z3 | `b0248f448d3a26cd88b1b50c604f909e3026d18d` | 08:28:47 | Out of memory |

The lead independently recomputed the seven keys for the three outer
entries, three full solver replies and focused Alt-Ergo result, and checked
the corresponding saved file hashes. Both full Why3 sessions contain the
same CVC5 resource count. Key matches, prior timestamps, raw replies and
millisecond attempt times together support the reuse diagnosis. There was
no live trace of file opens or independent capture of the full solver inputs.

## Disposition

[Commit 006bd7af11](https://github.com/berkeleynerd/silver/commit/006bd7af11)
separates the normal solver cache by the reviewed proof options and
Alire lock. The runner and provenance checker select the same directory.
A worker-count or source-only change keeps the directory. Existing
focused workspaces retain their own options check and lock directory.
Cold proofs still allocate fresh private state. No old cache entries
need to be moved or deleted.

The parser and its contract remain unchanged. A possible proof change
using the existing checked logical equality lemma was reviewed separately.
It remains a fallback only if fresh attempts fail. The next full audit must
check the selected directory and its initial state, the actual declaration
reader result, complete report coverage and matching provenance. The
changed report helper contracts in [#530](native-coverage-530.md)
require separate focused checks first.

GPT-6.3 Astra Max was selected for the solver diagnosis from 19:00:34
through 19:07:32 UTC and for the independent proof design review that
began at 19:00:29 UTC on December 13, 2026. Both were static reviews of
`b3d18d380a` and the retained inputs. Exact runtime settings, tokens and
cost were unavailable.
