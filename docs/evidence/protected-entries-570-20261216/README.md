# Indexed protected entry controls on Linux, 2026-12-16

[Records](records.json) · [Runtime references](runtime.json) ·
[Mailbox and service rules](../../protected-entries.md) ·
[Current issue](https://github.com/berkeleynerd/silver/issues/570)

These controls record the original producer and `Single_Entry` runtime.
For the current wait, service order, storage layout and compiler configuration
see [the #584 qualification](repair584/README.md).

## What ran

These are managed experimental producer runs on Linux x86-64. GNATprove
FSF 16.1.0 used all units, mode all, all reports, checks as errors, level 2,
CVC5, Z3 and Alt-Ergo, 100,000 steps, no timeout, 1,000 MiB per solver,
no inlining and no loop unrolling. This is the application policy.
The separate compiler verification policy allows 4,000 MiB per solver.
The proof and native projects use Ada 2022, assertions, overflow checking,
Ravenscar and sequential elaboration. All three application units use
index 1. The two builds used GNAT FSF 16.1.0 and GPRbuild 26.0.0 with
`-gnatdM`. The [earlier controls](../static-tasks-547-20261215/README.md)
provide the corresponding procedure-only cases.

For each run the eleven original files (three author files, six support
files, project and configuration) were checked against the prepared
journal. The six support files matched `src/`. Each finished analysis has
six original SPARK reports, the summary and SARIF checked against the
managed archive. For each indexed application ALI the first and final
bytes agreed. The record maps each filename to the SHA-256 of the
uncompressed bytes in `blobs/<digest>.gz`. It includes the application
Why orders, the run IDs, tool and input identities, affinity and timings.
[Fixture reader](../../../tests/entry_fixtures.py) ·
[Independent replay](../../../tests/test_static_task_audit.py)

| Control | Whole summary | Disposition |
| --- | ---: | --- |
| event, initially-open | 70 each | Both proved and built. The Boolean starts false and true respectively. Both executables were silent and alive with three threads after one second. The observer sent SIGTERM and reaped each process with status −15. |
| never-opens | 70 | Signal sets the initially false flag to false. Safety allows indefinite waiting. |
| null | 70 | Null entry action with an ineffectiveness advisory. |
| mailbox2 | 71 | The [sample](../../../samples/static_task_mailbox/) has the exact three author inputs. The entry owns the extra range check. |
| keyword2 | 71 | Consumer declared first, entry named Check, with a Why keyword escape. |
| overwrite2 | 71 | An overwritten Boolean assignment in Take exercises a genuine flow advisory. |
| no-call | 70 | Both workers signal. Silver requires coverage of both operations and excludes this case. |
| two-callers | 72 total, 2 unproved | Both workers call the entry. Both application reports have a high CONCURRENT_ACCESS diagnostic. The managed command failed. |
| bad-barrier | No complete report | `when not Pending` violates Simple_Barriers. |

An initial attempt (`20261216T015548-edee6f0ba886`) lacked the built Image
adapter. The affected job was stopped and the managed compiler build
`20261216T015739-c16292276c11` provided it. The first mailbox, keyword
and overwrite generators inserted declarations in executable positions.
The compiler rejected those inputs. The suffixed cases correct the
generator error. The original failures remain in the record. None
of those attempts contributes to a successful check.

## What the evidence establishes

In mailbox2 the declaration at line 5 owns `Gate.Take`. The package
report gives each worker both a ceiling check and a nontermination
check at its declaration. The entry's range check is at body line 14,
column 28. Its Why definition has the same owner and site. Signal
requires no arithmetic VC. A bare component read needs no arithmetic
check. Flow checks distinct callers and potentially blocking operations.
There is no independent success VC for queue capacity or barrier truth.

The [pinned translator](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L4683-L4699)
conjoins the barrier with the assumed precondition of the entry body.
In the retained `protected_example__gateT__take.gnat-json`, the comment
`Assume Pre of the subprogram protected_example.ads:5` precedes a
`W_ASSERT` of kind 2. It assumes the protected `Pending` field is true.
This is the state required to start service. Silver checks the scalar
action over the full declared domains. The [prefix proof](../../../proof/Silver/StaticTaskPrefix.lean)
also covers a false barrier and a caller who waits indefinitely.

The direct and locking edge uses `protected_example__gateT__take`.
The consumer's `ENTRY_CALLS 1` and the single `EK_MAX_QUEUE_LENGTH`
row instead name `protected_example__gate__take`. The latter row's zero
operand also occurs in the failing two-caller output. Caller uniqueness
comes from the original program. The reader checks the selected ALI
fields, including the `E_ENTRY` owner and the absence of other entry
calls in both units. Unselected producer details still rely on the
[tool assumptions](../../trusted-boundary.md#static-task-boundary).

## Storage and execution

The [procedure-only capacity analysis](../static-tasks-547-20261215/capacity.md)
already charges two parameterless full-domain bodies, two worker objects,
seven total owners, four worker VCs, up to ten package claims, six
dependency tokens and a read/write allowance for the whole protected
object in each scope. The replacement of one body by a parameterless
entry adds no owner, argument, copy-back, output, call edge or worker
proof site. Its only additional expression is a bare Boolean component
read. It consumes bytes of the same 4,096-byte pool and requires no
conversion, indexing, arithmetic or new flow object. A successful call
graph has no concurrency diagnostic. Ordinary scalar sites and flow
advisories remain charged to the same scopes. This retains the
86,946,959-byte projected application allowance under the existing
268,435,456-byte per-report bound. The two application reports use one
buffer in sequence. This calculation concerns projected SPARK data.

The [ALI reader](../../../src/silver_static_task_evidence.adb) streams
both files. A queue name contains disjoint package, singleton and entry
identifiers plus four separator bytes. The callable form adds one type
marker. The same name inequalities give limits of 996 bytes for the queue,
997 for the callable and 1,326 for the worker. Each fits in a 4,112-byte word. The six field slots and the
saved kind and target have room for eight such payloads, or 32,896
bytes per line record plus tags, lengths and alignment. Intermediate
globals words reuse the sixth slot. An overlong field cannot equal a
shorter retained name. Row multiplicities use a fixed census. Neither
file length nor the number of loop iterations grows this storage.

Both binders select `System.Tasking.Protected_Objects.Single_Entry`.
The object imports and installed source digests are in [runtime.json](runtime.json).
In GNAT 16.1, `s-tposen.ads` lines 268–274 hold a current call link
and a single queue link. `s-tposen.adb` lines 315–356 reuse the caller's
first task-control-block call record, evaluate the barrier under the
lock and release before waiting. Lines 250–295 check for an occupied
queue. Lines 381–411 remove a now-open call, run its action while
holding the object, unlock and then wake the original caller. A
subsequent iteration reuses the same record. There is no argument
payload. On this Linux x86-64 layout, `s-tposen.ads` lines 260–275 add
four eight-byte fields to the 112-byte protection record. At 13 bytes
per scalar declaration or more, the 4,096-byte source limit permits
at most 315 private fields. Allowing eight bytes each including padding
gives `144 + 8D ≤ 2,664` bytes for the object. The barrier and action
pointers in `s-taprob.ads` lines 129–153 use another 16 bytes.
`readelf --wide --symbols` on both saved event objects reports
152 bytes for `gate`, 16 for `gateTA` and 3,504 for each worker.
The two worker stack and activation allowances from the earlier
analysis still apply. Stack sufficiency, runtime correctness,
successful allocation and scheduling remain environment obligations.
Thread counts and bounded observation cannot demonstrate service or
prove a scheduling property.
