# Native policy integration — 2026-11-28

After the [original native unit run](../../bounded-library-packages-416-20261127/native-continuation/README.md#terminal-containing-unit-reconciliation--november-28)
terminated and all captured inputs/tools and final evidence were retained, the
lead's existing conditional integration authorization was exercised. The lead
was idle, no primary managed run remained, tracked primary files were clean,
and the active source-proof agent confirmed that its private work did not own
or mutate primary inputs.

| Prepared commit | Integrated primary commit | Change |
| --- | --- | --- |
| `82a03c1413` | `9fe8d31f28` | Shared native compiler timeout 30 → 60 seconds. |
| `84d9054704` | `15574a6410` | Independent review of the exact metadata annotation policy repair. |
| `2b85e2654a` | `a74d5e6d0d` | Recognize only the reviewed qualified metadata proof-abstraction annotations. |

The only conflict was two appended session-memory entries. Both dated owner
decisions were retained. The integrated `scripts/check_evidence.py` and
`tests/test_evidence.py` exactly match prepared commit `2b85e2654a`. Among the
original native run's 2,641 captured inputs, only `scripts/check_evidence.py`
changed after evidence retention; all native Ada/GPR inputs remain unchanged.
The original run retains its actual 30-second policy and failed outcome.

Managed run `20261128T061259-eb89379f1a83` passed all **79 auditor tests** on
the integrated primary inputs. The tests reported 3.144 seconds; the managed
duration, all input hashes and the automatic four-worker allocation on CPUs
2,3,6,7 are retained in the [summary](20261128T061259-eb89379f1a83/summary.json)
and compressed events/log. This checks Python auditor behavior, not native
obligation discharge. Every captured test input matched a post-run rehash.

Primary HEAD is `a74d5e6d0d`; tracked files are clean, with the pre-existing
untracked `tmp/` preserved. No source-contract repair, new native proof,
publication, merge or issue closure occurred. Eight unresolved native checks
and the separate complete-assurance checkpoints remain pending. The active
private Lean source batch was left undisturbed. CLI memory was not updated;
the live harness goal is null and runtime model/effort remains unexposed.
