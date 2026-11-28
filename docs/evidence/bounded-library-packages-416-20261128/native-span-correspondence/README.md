# Native reader span-contract correspondence

The native repair adds five true Static postconditions without changing reader
bodies or the existing Runtime postconditions. The frozen native source is commit
`7febe95accc53ada7eb8729f05824bb6e84ede78`. All five callee and four affected
caller checks passed under the canonical whole-helper policy, including all
eight original failed roots. The native sibling retains those report packets
and owns the complete native audit.

`NativeTypeSpanContracts` proves positive successful input positions for
`Read_Reference`, `Scalar_Type_At` and `Array_Type_At`, and strict consumption
past initial trivia for `Read_Reference`, `Scalar_Type_At`, `Function_Type_At`
and `Formal_Type_At`. The bounds cover every bounded cursor, including zero and
rejected inputs: the success premises are the implications in the native
postconditions, not restrictions on the reader input domains. The reference
result also follows for arbitrary interpreted lexical callees under the existing
body equation. Existing runtime contracts and source interpretation domains
are unchanged.

## Focused model check

Managed run `20261128T133053-1229f798b48d` passed `Silver.NativeTypeSpanContracts`
on Linux x86-64 with 20,202 freshly audited declarations. It used six automatically
available workers and six threads per process, 8192 MiB per process, on CPUs 2–7,
while the frozen original source batch held CPUs 0–1. The native sibling released
its six-worker share at a completed helper boundary and resumed after this check.

The managed run took 36.394 seconds. All 1,772 captured source
inputs and both tools matched before any subsequent mutation. The retained
[run packet](20261128T133053-1229f798b48d/input-recheck.json) includes logs, events, evidence and
that input recheck. No independent kernel replay was requested.

This check still captured the earlier native header bytes in the isolated proof
worktree. It establishes the new mathematical contract facts, not yet exact
correspondence to the changed native headers. The reviewed header literals, protected source shapes and affected actual-source
checks were subsequently synchronized to the final caller-checked native
snapshot. Their separate validation is recorded below. No complete native or
feature assurance is claimed by the earlier model check.

Model file SHA256 at this check:
`617828761db3a5684a1989df9e77110b614dd37c8b7e0ee430485b9001809543`.
The source-correspondence role continues under the previously confirmed Astra
Max setting; current-turn runtime metadata, agent elapsed time, tokens and cost
were not independently exposed. Independent critical review is coordinated by
the lead. The harness goal was absent; CLI memory was not updated.

## Reviewed exact-source adaptation

The [independent critical review](review.md) accepted all eight final proof
inputs without blocking findings. It independently compared the complete
101,146-token output body and 1,277-token scalar specification against the frozen
native commit. Exactly the five full headers changed; runtime predicates,
preconditions, bodies, recursive domains and aggregate field inventories remain
intact. The scalar and array full-header equalities are factored into
`NativeTypeSpanSourceParts` and consumed unchanged by the existing complete
candidates. Function/formal headers retain their existing separate source leaves.

All candidate preimages, final native hashes and reviewed proof hashes matched
before applying the changes. The isolated tree also received the exact primary
`proof/Silver.lean` aggregate with the `ApplicationPackageOriginalSourceAssurance`
import. Before that synchronization, an independent content comparison across
1,819 local source/proof/script/configuration files and 1,818 primary files found
only that aggregate difference and the new model file. The parent primary was
`1ffb810731d1f089eec77dec5587aebd51b9f682`; its next commit only adds terminal
evidence for the earlier failed source batch.

Focused run `20261128T140407-87892c7a36ee` checked the model, both new full
scalar/array header equalities, the existing function/formal specification leaves,
complete `ScalarExpressionSourceChecks` (including the reference contract and
full specification pin), and the authoritative `OutputSourceBridge`. It uses
two explicit workers and two threads per process at 16384 MiB on CPUs 0–1. The
resource reason reserves CPUs 2–7 for native assurance under the eight-CPU ceiling.
The run disappeared around 14:58 UTC without a durable finish event or a proof
diagnostic. The changed header checks, complete scalar-expression checks and
six regenerated output line chunks had completed; the last chunk remained
unfinished. No fresh aggregate audit ran. No reboot or kernel OOM/kill diagnostic
was observed; the cause remains unknown. The native full audit was also
interrupted, separately retained by its owner.

Before resuming, all 1,773 captured sources and both tools matched. The
[interruption packet](20261128T140407-87892c7a36ee/input-recheck.json) retains raw
events, both logs and completed artifact identities without inventing a finish
time, duration or success. Its original ledger is unchanged. The ordinary
terminal-retention script had rejected the missing finish record before writing;
a separate interruption retainer preserved the available evidence honestly.

Run `20261128T150734-3b3d12f03424` resumed the identical focused scope on the same
source/tool inputs and two-worker/two-thread allocation. It passed in 1,259.005
seconds, including `OutputSourceBridge` and a fresh audit of 107,900 declarations
using only the permitted foundations `propext`, `Classical.choice` and
`Quot.sound`. Completed objects were retained, with no clean build or independent
replay. The final output line chunk took 712 seconds and its complete certificate
took 419 seconds. All 1,773 captured sources and both tools matched before any
subsequent mutation. The [successful focused packet](20261128T150734-3b3d12f03424/input-recheck.json)
retains the canonical events, log and evidence. Periodic execution-session
polling supplied another observation; the earlier interruption's cause remains
unknown.

## Primary synchronization and certificate parity

After retaining focused success, a guarded transition synchronized the exact
primary aggregate from `5416683d0a` and the two reviewed source-binding files
from `f2504c5ca5`. These include the complete Boolean-initializer extraction and
authoritative package-spelling and initializer witnesses. Their fresh package
source validation remains pending; the preceding span run did not capture
these subsequent changes.

The same transition copied exactly 14 generated candidates from the runner's
workspace: package-bindings specification, scalar-expression specification,
names specification and body, output specification and body, and all eight
output line chunks. It checked the complete 44-candidate inventory, exact
preimages, originating native files, generator/workspace identities and all
captured source/tool inputs before writing. The complete output aggregator and
chunks were copied together without manual theorem edits. The
[synchronization record](source-synchronization.json) retains all before/after
hashes and the primary commit.

The existing `test_checked_in_certificates_equal_regeneration` test passed in
5.204 seconds under managed run `20261128T152911-fa1ec3ef935b` (9.176 seconds
including the runner). It regenerated and compared all 44 candidates on Linux
x86-64, using two automatically allocated workers on CPUs 0–1, after the Lean
workspace lease ended. All 1,989 captured inputs matched at retention. The
[parity packet](20261128T152911-fa1ec3ef935b/input-recheck.json) records the events,
test log, generator identity and full candidate hashes. This establishes
generated-source parity; candidates outside the focused import closure still
need their final Lean source checks.

A final [handoff comparison](handoff-comparison.json) against primary
`e51fd8ae2d` checked 1,819 source, proof, runner and configuration paths. The only
22 differences are the eight exact independently reviewed proof inputs and the
14 generated candidate copies. All native and runner inputs and the three
synchronized primary proof files match.

The subsequent combined source and complete-project checks remain pending. New
native driver obligations and advisory-classification questions were exposed by
the interrupted native audit. The lead owns their disposition and the final
input snapshot; the current span gate retains its exact frozen native scope.

At this handoff the implementation and generated candidates are ready for
primary integration. No native or Lean process remains active here. The next
authorized source batch covers `ApplicationPackageDeclarationsSourceChecks`,
`ApplicationPackageSpellingSourceChecks`, `ApplicationPackageSourceActual`,
`ApplicationPackageOriginalSourceAssurance`, `PredicateCorrespondence` and
`PredicateExamples`, followed by the complete `check_lean.py --provenance`
checkpoint. Both wait for settled native/source inputs. The harness goal was
absent; CLI memory was not updated. This continuation used the previously
selected Astra Max source role; current runtime model/effort and agent
time/token/cost measurements were not independently available.
